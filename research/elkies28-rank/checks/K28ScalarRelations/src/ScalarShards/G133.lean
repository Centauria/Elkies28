import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z031
import roots.K28Z032

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G133
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem395 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C395.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem396 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C396.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem397 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C397.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem398 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C398.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row146848
local instance : Fact (Nat.Prime 1007711) := ⟨Elkies28.K28Z031.datum585.prime⟩
noncomputable def split : SplitData 1007711 where
  t0 := Elkies28.K28Z031.datum585.translatedRoot
  t1 := Elkies28.K28Z031.datum586.translatedRoot
  t2 := Elkies28.K28Z031.datum587.translatedRoot
  exponent := Elkies28.K28Z031.datum585.exponent
  root0 := Elkies28.K28Z031.datum585.root
  root1 := Elkies28.K28Z031.datum586.root
  root2 := Elkies28.K28Z031.datum587.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79002, by decide⟩ ⟨79003, by decide⟩ ⟨79004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146848) = [(79002, 2), (79003, 2), (79004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum585 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum586 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum587 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum585 (mem395 Elkies28.K28Z031.datum585 hm0) ⟨79002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum586 (mem395 Elkies28.K28Z031.datum586 hm1) ⟨79003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum587 (mem395 Elkies28.K28Z031.datum587 hm2) ⟨79004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146848

namespace Row146849
local instance : Fact (Nat.Prime 1007719) := ⟨Elkies28.K28Z031.datum588.prime⟩
noncomputable def split : SplitData 1007719 where
  t0 := Elkies28.K28Z031.datum588.translatedRoot
  t1 := Elkies28.K28Z031.datum589.translatedRoot
  t2 := Elkies28.K28Z031.datum590.translatedRoot
  exponent := Elkies28.K28Z031.datum588.exponent
  root0 := Elkies28.K28Z031.datum588.root
  root1 := Elkies28.K28Z031.datum589.root
  root2 := Elkies28.K28Z031.datum590.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79005, by decide⟩ ⟨79006, by decide⟩ ⟨79007, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146849) = [(79005, 2), (79006, 2), (79007, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum588 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum589 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum590 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum588 (mem395 Elkies28.K28Z031.datum588 hm0) ⟨79005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum589 (mem395 Elkies28.K28Z031.datum589 hm1) ⟨79006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum590 (mem395 Elkies28.K28Z031.datum590 hm2) ⟨79007, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146849

namespace Row146850
local instance : Fact (Nat.Prime 1007723) := ⟨Elkies28.K28Z031.datum591.prime⟩
noncomputable def split : SplitData 1007723 where
  t0 := Elkies28.K28Z031.datum591.translatedRoot
  t1 := Elkies28.K28Z031.datum592.translatedRoot
  t2 := Elkies28.K28Z031.datum593.translatedRoot
  exponent := Elkies28.K28Z031.datum591.exponent
  root0 := Elkies28.K28Z031.datum591.root
  root1 := Elkies28.K28Z031.datum592.root
  root2 := Elkies28.K28Z031.datum593.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79008, by decide⟩ ⟨79009, by decide⟩ ⟨79010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146850) = [(79008, 2), (79009, 2), (79010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum591 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum592 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum593 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum591 (mem395 Elkies28.K28Z031.datum591 hm0) ⟨79008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum592 (mem395 Elkies28.K28Z031.datum592 hm1) ⟨79009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum593 (mem395 Elkies28.K28Z031.datum593 hm2) ⟨79010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146850

namespace Row146851
local instance : Fact (Nat.Prime 1007749) := ⟨Elkies28.K28Z031.datum595.prime⟩
noncomputable def split : SplitData 1007749 where
  t0 := Elkies28.K28Z031.datum595.translatedRoot
  t1 := Elkies28.K28Z031.datum596.translatedRoot
  t2 := Elkies28.K28Z031.datum597.translatedRoot
  exponent := Elkies28.K28Z031.datum595.exponent
  root0 := Elkies28.K28Z031.datum595.root
  root1 := Elkies28.K28Z031.datum596.root
  root2 := Elkies28.K28Z031.datum597.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79012, by decide⟩ ⟨79013, by decide⟩ ⟨79014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146851) = [(79012, 2), (79013, 2), (79014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum595 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum596 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum597 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum595 (mem395 Elkies28.K28Z031.datum595 hm0) ⟨79012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum596 (mem395 Elkies28.K28Z031.datum596 hm1) ⟨79013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum597 (mem395 Elkies28.K28Z031.datum597 hm2) ⟨79014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146851

namespace Row146852
local instance : Fact (Nat.Prime 1007873) := ⟨Elkies28.K28Z031.datum606.prime⟩
noncomputable def split : SplitData 1007873 where
  t0 := Elkies28.K28Z031.datum606.translatedRoot
  t1 := Elkies28.K28Z031.datum607.translatedRoot
  t2 := Elkies28.K28Z031.datum608.translatedRoot
  exponent := Elkies28.K28Z031.datum606.exponent
  root0 := Elkies28.K28Z031.datum606.root
  root1 := Elkies28.K28Z031.datum607.root
  root2 := Elkies28.K28Z031.datum608.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79023, by decide⟩ ⟨79024, by decide⟩ ⟨79025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146852) = [(79023, 2), (79024, 2), (79025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum606 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum607 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum608 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum606 (mem395 Elkies28.K28Z031.datum606 hm0) ⟨79023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum607 (mem395 Elkies28.K28Z031.datum607 hm1) ⟨79024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum608 (mem395 Elkies28.K28Z031.datum608 hm2) ⟨79025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146852

namespace Row146853
local instance : Fact (Nat.Prime 1008013) := ⟨Elkies28.K28Z031.datum615.prime⟩
noncomputable def split : SplitData 1008013 where
  t0 := Elkies28.K28Z031.datum615.translatedRoot
  t1 := Elkies28.K28Z031.datum616.translatedRoot
  t2 := Elkies28.K28Z031.datum617.translatedRoot
  exponent := Elkies28.K28Z031.datum615.exponent
  root0 := Elkies28.K28Z031.datum615.root
  root1 := Elkies28.K28Z031.datum616.root
  root2 := Elkies28.K28Z031.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79032, by decide⟩ ⟨79033, by decide⟩ ⟨79034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146853) = [(79032, 2), (79033, 2), (79034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum615 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum616 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum617 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum615 (mem395 Elkies28.K28Z031.datum615 hm0) ⟨79032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum616 (mem395 Elkies28.K28Z031.datum616 hm1) ⟨79033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum617 (mem395 Elkies28.K28Z031.datum617 hm2) ⟨79034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146853

namespace Row146854
local instance : Fact (Nat.Prime 1008041) := ⟨Elkies28.K28Z031.datum621.prime⟩
noncomputable def split : SplitData 1008041 where
  t0 := Elkies28.K28Z031.datum621.translatedRoot
  t1 := Elkies28.K28Z031.datum622.translatedRoot
  t2 := Elkies28.K28Z031.datum623.translatedRoot
  exponent := Elkies28.K28Z031.datum621.exponent
  root0 := Elkies28.K28Z031.datum621.root
  root1 := Elkies28.K28Z031.datum622.root
  root2 := Elkies28.K28Z031.datum623.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79038, by decide⟩ ⟨79039, by decide⟩ ⟨79040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146854) = [(79038, 2), (79039, 2), (79040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum621 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum622 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum623 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum621 (mem395 Elkies28.K28Z031.datum621 hm0) ⟨79038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum622 (mem395 Elkies28.K28Z031.datum622 hm1) ⟨79039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum623 (mem395 Elkies28.K28Z031.datum623 hm2) ⟨79040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146854

namespace Row146855
local instance : Fact (Nat.Prime 1008101) := ⟨Elkies28.K28Z031.datum625.prime⟩
noncomputable def split : SplitData 1008101 where
  t0 := Elkies28.K28Z031.datum625.translatedRoot
  t1 := Elkies28.K28Z031.datum626.translatedRoot
  t2 := Elkies28.K28Z031.datum627.translatedRoot
  exponent := Elkies28.K28Z031.datum625.exponent
  root0 := Elkies28.K28Z031.datum625.root
  root1 := Elkies28.K28Z031.datum626.root
  root2 := Elkies28.K28Z031.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79042, by decide⟩ ⟨79043, by decide⟩ ⟨79044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146855) = [(79042, 2), (79043, 2), (79044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum625 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum626 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum627 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum625 (mem395 Elkies28.K28Z031.datum625 hm0) ⟨79042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum626 (mem395 Elkies28.K28Z031.datum626 hm1) ⟨79043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum627 (mem395 Elkies28.K28Z031.datum627 hm2) ⟨79044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146855

namespace Row146856
local instance : Fact (Nat.Prime 1008131) := ⟨Elkies28.K28Z031.datum628.prime⟩
noncomputable def split : SplitData 1008131 where
  t0 := Elkies28.K28Z031.datum628.translatedRoot
  t1 := Elkies28.K28Z031.datum629.translatedRoot
  t2 := Elkies28.K28Z031.datum630.translatedRoot
  exponent := Elkies28.K28Z031.datum628.exponent
  root0 := Elkies28.K28Z031.datum628.root
  root1 := Elkies28.K28Z031.datum629.root
  root2 := Elkies28.K28Z031.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79045, by decide⟩ ⟨79046, by decide⟩ ⟨79047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146856) = [(79045, 2), (79046, 2), (79047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum628 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum629 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum630 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum628 (mem395 Elkies28.K28Z031.datum628 hm0) ⟨79045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum629 (mem395 Elkies28.K28Z031.datum629 hm1) ⟨79046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum630 (mem395 Elkies28.K28Z031.datum630 hm2) ⟨79047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146856

namespace Row146857
local instance : Fact (Nat.Prime 1008347) := ⟨Elkies28.K28Z031.datum642.prime⟩
noncomputable def split : SplitData 1008347 where
  t0 := Elkies28.K28Z031.datum642.translatedRoot
  t1 := Elkies28.K28Z031.datum643.translatedRoot
  t2 := Elkies28.K28Z031.datum644.translatedRoot
  exponent := Elkies28.K28Z031.datum642.exponent
  root0 := Elkies28.K28Z031.datum642.root
  root1 := Elkies28.K28Z031.datum643.root
  root2 := Elkies28.K28Z031.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79059, by decide⟩ ⟨79060, by decide⟩ ⟨79061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146857) = [(79059, 2), (79060, 2), (79061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum642 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum643 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum644 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum642 (mem395 Elkies28.K28Z031.datum642 hm0) ⟨79059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum643 (mem395 Elkies28.K28Z031.datum643 hm1) ⟨79060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum644 (mem395 Elkies28.K28Z031.datum644 hm2) ⟨79061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146857

namespace Row146858
local instance : Fact (Nat.Prime 1008503) := ⟨Elkies28.K28Z031.datum655.prime⟩
noncomputable def split : SplitData 1008503 where
  t0 := Elkies28.K28Z031.datum655.translatedRoot
  t1 := Elkies28.K28Z031.datum656.translatedRoot
  t2 := Elkies28.K28Z031.datum657.translatedRoot
  exponent := Elkies28.K28Z031.datum655.exponent
  root0 := Elkies28.K28Z031.datum655.root
  root1 := Elkies28.K28Z031.datum656.root
  root2 := Elkies28.K28Z031.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79072, by decide⟩ ⟨79073, by decide⟩ ⟨79074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146858) = [(79072, 2), (79073, 2), (79074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum655 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum656 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum657 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum655 (mem395 Elkies28.K28Z031.datum655 hm0) ⟨79072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum656 (mem395 Elkies28.K28Z031.datum656 hm1) ⟨79073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum657 (mem395 Elkies28.K28Z031.datum657 hm2) ⟨79074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146858

namespace Row146859
local instance : Fact (Nat.Prime 1008607) := ⟨Elkies28.K28Z031.datum663.prime⟩
noncomputable def split : SplitData 1008607 where
  t0 := Elkies28.K28Z031.datum663.translatedRoot
  t1 := Elkies28.K28Z031.datum664.translatedRoot
  t2 := Elkies28.K28Z031.datum665.translatedRoot
  exponent := Elkies28.K28Z031.datum663.exponent
  root0 := Elkies28.K28Z031.datum663.root
  root1 := Elkies28.K28Z031.datum664.root
  root2 := Elkies28.K28Z031.datum665.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79080, by decide⟩ ⟨79081, by decide⟩ ⟨79082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146859) = [(79080, 2), (79081, 2), (79082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum663 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum664 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum665 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum663 (mem395 Elkies28.K28Z031.datum663 hm0) ⟨79080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum664 (mem395 Elkies28.K28Z031.datum664 hm1) ⟨79081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum665 (mem395 Elkies28.K28Z031.datum665 hm2) ⟨79082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146859

namespace Row146860
local instance : Fact (Nat.Prime 1008659) := ⟨Elkies28.K28Z031.datum667.prime⟩
noncomputable def split : SplitData 1008659 where
  t0 := Elkies28.K28Z031.datum667.translatedRoot
  t1 := Elkies28.K28Z031.datum668.translatedRoot
  t2 := Elkies28.K28Z031.datum669.translatedRoot
  exponent := Elkies28.K28Z031.datum667.exponent
  root0 := Elkies28.K28Z031.datum667.root
  root1 := Elkies28.K28Z031.datum668.root
  root2 := Elkies28.K28Z031.datum669.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79084, by decide⟩ ⟨79085, by decide⟩ ⟨79086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146860) = [(79084, 2), (79085, 2), (79086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum667 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum668 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum669 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum667 (mem395 Elkies28.K28Z031.datum667 hm0) ⟨79084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum668 (mem395 Elkies28.K28Z031.datum668 hm1) ⟨79085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum669 (mem395 Elkies28.K28Z031.datum669 hm2) ⟨79086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146860

namespace Row146861
local instance : Fact (Nat.Prime 1008773) := ⟨Elkies28.K28Z031.datum672.prime⟩
noncomputable def split : SplitData 1008773 where
  t0 := Elkies28.K28Z031.datum672.translatedRoot
  t1 := Elkies28.K28Z031.datum673.translatedRoot
  t2 := Elkies28.K28Z031.datum674.translatedRoot
  exponent := Elkies28.K28Z031.datum672.exponent
  root0 := Elkies28.K28Z031.datum672.root
  root1 := Elkies28.K28Z031.datum673.root
  root2 := Elkies28.K28Z031.datum674.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79089, by decide⟩ ⟨79090, by decide⟩ ⟨79091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146861) = [(79089, 2), (79090, 2), (79091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum672 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum673 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum674 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum672 (mem395 Elkies28.K28Z031.datum672 hm0) ⟨79089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum673 (mem395 Elkies28.K28Z031.datum673 hm1) ⟨79090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum674 (mem395 Elkies28.K28Z031.datum674 hm2) ⟨79091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146861

namespace Row146862
local instance : Fact (Nat.Prime 1008779) := ⟨Elkies28.K28Z031.datum675.prime⟩
noncomputable def split : SplitData 1008779 where
  t0 := Elkies28.K28Z031.datum675.translatedRoot
  t1 := Elkies28.K28Z031.datum676.translatedRoot
  t2 := Elkies28.K28Z031.datum677.translatedRoot
  exponent := Elkies28.K28Z031.datum675.exponent
  root0 := Elkies28.K28Z031.datum675.root
  root1 := Elkies28.K28Z031.datum676.root
  root2 := Elkies28.K28Z031.datum677.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79092, by decide⟩ ⟨79093, by decide⟩ ⟨79094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146862) = [(79092, 2), (79093, 2), (79094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum675 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum676 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum677 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum675 (mem395 Elkies28.K28Z031.datum675 hm0) ⟨79092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum676 (mem395 Elkies28.K28Z031.datum676 hm1) ⟨79093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum677 (mem395 Elkies28.K28Z031.datum677 hm2) ⟨79094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146862

namespace Row146863
local instance : Fact (Nat.Prime 1008829) := ⟨Elkies28.K28Z031.datum680.prime⟩
noncomputable def split : SplitData 1008829 where
  t0 := Elkies28.K28Z031.datum680.translatedRoot
  t1 := Elkies28.K28Z031.datum681.translatedRoot
  t2 := Elkies28.K28Z031.datum682.translatedRoot
  exponent := Elkies28.K28Z031.datum680.exponent
  root0 := Elkies28.K28Z031.datum680.root
  root1 := Elkies28.K28Z031.datum681.root
  root2 := Elkies28.K28Z031.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79097, by decide⟩ ⟨79098, by decide⟩ ⟨79099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146863) = [(79097, 2), (79098, 2), (79099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum680 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum681 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum682 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum680 (mem395 Elkies28.K28Z031.datum680 hm0) ⟨79097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum681 (mem395 Elkies28.K28Z031.datum681 hm1) ⟨79098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum682 (mem395 Elkies28.K28Z031.datum682 hm2) ⟨79099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146863

namespace Row146864
local instance : Fact (Nat.Prime 1009037) := ⟨Elkies28.K28Z031.datum692.prime⟩
noncomputable def split : SplitData 1009037 where
  t0 := Elkies28.K28Z031.datum692.translatedRoot
  t1 := Elkies28.K28Z031.datum693.translatedRoot
  t2 := Elkies28.K28Z031.datum694.translatedRoot
  exponent := Elkies28.K28Z031.datum692.exponent
  root0 := Elkies28.K28Z031.datum692.root
  root1 := Elkies28.K28Z031.datum693.root
  root2 := Elkies28.K28Z031.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79109, by decide⟩ ⟨79110, by decide⟩ ⟨79111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146864) = [(79109, 2), (79110, 2), (79111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum692 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum693 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum694 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum692 (mem395 Elkies28.K28Z031.datum692 hm0) ⟨79109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum693 (mem395 Elkies28.K28Z031.datum693 hm1) ⟨79110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum694 (mem395 Elkies28.K28Z031.datum694 hm2) ⟨79111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146864

namespace Row146865
local instance : Fact (Nat.Prime 1009189) := ⟨Elkies28.K28Z031.datum699.prime⟩
noncomputable def split : SplitData 1009189 where
  t0 := Elkies28.K28Z031.datum699.translatedRoot
  t1 := Elkies28.K28Z031.datum700.translatedRoot
  t2 := Elkies28.K28Z031.datum701.translatedRoot
  exponent := Elkies28.K28Z031.datum699.exponent
  root0 := Elkies28.K28Z031.datum699.root
  root1 := Elkies28.K28Z031.datum700.root
  root2 := Elkies28.K28Z031.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79116, by decide⟩ ⟨79117, by decide⟩ ⟨79118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146865) = [(79116, 2), (79117, 2), (79118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum699 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum700 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum701 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum699 (mem395 Elkies28.K28Z031.datum699 hm0) ⟨79116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum700 (mem395 Elkies28.K28Z031.datum700 hm1) ⟨79117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum701 (mem395 Elkies28.K28Z031.datum701 hm2) ⟨79118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146865

namespace Row146866
local instance : Fact (Nat.Prime 1009199) := ⟨Elkies28.K28Z031.datum703.prime⟩
noncomputable def split : SplitData 1009199 where
  t0 := Elkies28.K28Z031.datum703.translatedRoot
  t1 := Elkies28.K28Z031.datum704.translatedRoot
  t2 := Elkies28.K28Z031.datum705.translatedRoot
  exponent := Elkies28.K28Z031.datum703.exponent
  root0 := Elkies28.K28Z031.datum703.root
  root1 := Elkies28.K28Z031.datum704.root
  root2 := Elkies28.K28Z031.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79120, by decide⟩ ⟨79121, by decide⟩ ⟨79122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146866) = [(79120, 2), (79121, 2), (79122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum703 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum704 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum705 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum703 (mem395 Elkies28.K28Z031.datum703 hm0) ⟨79120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum704 (mem395 Elkies28.K28Z031.datum704 hm1) ⟨79121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum705 (mem395 Elkies28.K28Z031.datum705 hm2) ⟨79122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146866

namespace Row146867
local instance : Fact (Nat.Prime 1009259) := ⟨Elkies28.K28Z031.datum708.prime⟩
noncomputable def split : SplitData 1009259 where
  t0 := Elkies28.K28Z031.datum708.translatedRoot
  t1 := Elkies28.K28Z031.datum709.translatedRoot
  t2 := Elkies28.K28Z031.datum710.translatedRoot
  exponent := Elkies28.K28Z031.datum708.exponent
  root0 := Elkies28.K28Z031.datum708.root
  root1 := Elkies28.K28Z031.datum709.root
  root2 := Elkies28.K28Z031.datum710.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79125, by decide⟩ ⟨79126, by decide⟩ ⟨79127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146867) = [(79125, 2), (79126, 2), (79127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum708 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum709 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum710 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum708 (mem395 Elkies28.K28Z031.datum708 hm0) ⟨79125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum709 (mem395 Elkies28.K28Z031.datum709 hm1) ⟨79126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum710 (mem395 Elkies28.K28Z031.datum710 hm2) ⟨79127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146867

namespace Row146868
local instance : Fact (Nat.Prime 1009319) := ⟨Elkies28.K28Z031.datum714.prime⟩
noncomputable def split : SplitData 1009319 where
  t0 := Elkies28.K28Z031.datum714.translatedRoot
  t1 := Elkies28.K28Z031.datum715.translatedRoot
  t2 := Elkies28.K28Z031.datum716.translatedRoot
  exponent := Elkies28.K28Z031.datum714.exponent
  root0 := Elkies28.K28Z031.datum714.root
  root1 := Elkies28.K28Z031.datum715.root
  root2 := Elkies28.K28Z031.datum716.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79131, by decide⟩ ⟨79132, by decide⟩ ⟨79133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146868) = [(79131, 2), (79132, 2), (79133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum714 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum715 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum716 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum714 (mem395 Elkies28.K28Z031.datum714 hm0) ⟨79131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum715 (mem395 Elkies28.K28Z031.datum715 hm1) ⟨79132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum716 (mem395 Elkies28.K28Z031.datum716 hm2) ⟨79133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146868

namespace Row146869
local instance : Fact (Nat.Prime 1009727) := ⟨Elkies28.K28Z031.datum740.prime⟩
noncomputable def split : SplitData 1009727 where
  t0 := Elkies28.K28Z031.datum740.translatedRoot
  t1 := Elkies28.K28Z031.datum741.translatedRoot
  t2 := Elkies28.K28Z031.datum742.translatedRoot
  exponent := Elkies28.K28Z031.datum740.exponent
  root0 := Elkies28.K28Z031.datum740.root
  root1 := Elkies28.K28Z031.datum741.root
  root2 := Elkies28.K28Z031.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79157, by decide⟩ ⟨79158, by decide⟩ ⟨79159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146869) = [(79157, 2), (79158, 2), (79159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum740 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum741 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum742 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum740 (mem395 Elkies28.K28Z031.datum740 hm0) ⟨79157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum741 (mem395 Elkies28.K28Z031.datum741 hm1) ⟨79158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum742 (mem395 Elkies28.K28Z031.datum742 hm2) ⟨79159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146869

namespace Row146870
local instance : Fact (Nat.Prime 1009781) := ⟨Elkies28.K28Z031.datum744.prime⟩
noncomputable def split : SplitData 1009781 where
  t0 := Elkies28.K28Z031.datum744.translatedRoot
  t1 := Elkies28.K28Z031.datum745.translatedRoot
  t2 := Elkies28.K28Z031.datum746.translatedRoot
  exponent := Elkies28.K28Z031.datum744.exponent
  root0 := Elkies28.K28Z031.datum744.root
  root1 := Elkies28.K28Z031.datum745.root
  root2 := Elkies28.K28Z031.datum746.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79161, by decide⟩ ⟨79162, by decide⟩ ⟨79163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146870) = [(79161, 2), (79162, 2), (79163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum744 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum745 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum746 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum744 (mem395 Elkies28.K28Z031.datum744 hm0) ⟨79161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum745 (mem395 Elkies28.K28Z031.datum745 hm1) ⟨79162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum746 (mem395 Elkies28.K28Z031.datum746 hm2) ⟨79163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146870

namespace Row146871
local instance : Fact (Nat.Prime 1009807) := ⟨Elkies28.K28Z031.datum747.prime⟩
noncomputable def split : SplitData 1009807 where
  t0 := Elkies28.K28Z031.datum747.translatedRoot
  t1 := Elkies28.K28Z031.datum748.translatedRoot
  t2 := Elkies28.K28Z031.datum749.translatedRoot
  exponent := Elkies28.K28Z031.datum747.exponent
  root0 := Elkies28.K28Z031.datum747.root
  root1 := Elkies28.K28Z031.datum748.root
  root2 := Elkies28.K28Z031.datum749.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79164, by decide⟩ ⟨79165, by decide⟩ ⟨79166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146871) = [(79164, 2), (79165, 2), (79166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum747 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum748 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum749 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum747 (mem395 Elkies28.K28Z031.datum747 hm0) ⟨79164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum748 (mem395 Elkies28.K28Z031.datum748 hm1) ⟨79165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum749 (mem395 Elkies28.K28Z031.datum749 hm2) ⟨79166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146871

namespace Row146872
local instance : Fact (Nat.Prime 1009873) := ⟨Elkies28.K28Z031.datum751.prime⟩
noncomputable def split : SplitData 1009873 where
  t0 := Elkies28.K28Z031.datum751.translatedRoot
  t1 := Elkies28.K28Z031.datum752.translatedRoot
  t2 := Elkies28.K28Z031.datum753.translatedRoot
  exponent := Elkies28.K28Z031.datum751.exponent
  root0 := Elkies28.K28Z031.datum751.root
  root1 := Elkies28.K28Z031.datum752.root
  root2 := Elkies28.K28Z031.datum753.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79168, by decide⟩ ⟨79169, by decide⟩ ⟨79170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146872) = [(79168, 2), (79169, 2), (79170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum751 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum752 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum753 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum751 (mem395 Elkies28.K28Z031.datum751 hm0) ⟨79168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum752 (mem395 Elkies28.K28Z031.datum752 hm1) ⟨79169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum753 (mem395 Elkies28.K28Z031.datum753 hm2) ⟨79170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146872

namespace Row146873
local instance : Fact (Nat.Prime 1009963) := ⟨Elkies28.K28Z031.datum759.prime⟩
noncomputable def split : SplitData 1009963 where
  t0 := Elkies28.K28Z031.datum759.translatedRoot
  t1 := Elkies28.K28Z031.datum760.translatedRoot
  t2 := Elkies28.K28Z031.datum761.translatedRoot
  exponent := Elkies28.K28Z031.datum759.exponent
  root0 := Elkies28.K28Z031.datum759.root
  root1 := Elkies28.K28Z031.datum760.root
  root2 := Elkies28.K28Z031.datum761.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79176, by decide⟩ ⟨79177, by decide⟩ ⟨79178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146873) = [(79176, 2), (79177, 2), (79178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum759 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum760 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum761 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum759 (mem395 Elkies28.K28Z031.datum759 hm0) ⟨79176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum760 (mem395 Elkies28.K28Z031.datum760 hm1) ⟨79177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum761 (mem395 Elkies28.K28Z031.datum761 hm2) ⟨79178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146873

namespace Row146874
local instance : Fact (Nat.Prime 1009997) := ⟨Elkies28.K28Z031.datum764.prime⟩
noncomputable def split : SplitData 1009997 where
  t0 := Elkies28.K28Z031.datum764.translatedRoot
  t1 := Elkies28.K28Z031.datum765.translatedRoot
  t2 := Elkies28.K28Z031.datum766.translatedRoot
  exponent := Elkies28.K28Z031.datum764.exponent
  root0 := Elkies28.K28Z031.datum764.root
  root1 := Elkies28.K28Z031.datum765.root
  root2 := Elkies28.K28Z031.datum766.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79181, by decide⟩ ⟨79182, by decide⟩ ⟨79183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146874) = [(79181, 2), (79182, 2), (79183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum764 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum765 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum766 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum764 (mem395 Elkies28.K28Z031.datum764 hm0) ⟨79181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum765 (mem395 Elkies28.K28Z031.datum765 hm1) ⟨79182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum766 (mem395 Elkies28.K28Z031.datum766 hm2) ⟨79183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146874

namespace Row146875
local instance : Fact (Nat.Prime 1010083) := ⟨Elkies28.K28Z031.datum770.prime⟩
noncomputable def split : SplitData 1010083 where
  t0 := Elkies28.K28Z031.datum770.translatedRoot
  t1 := Elkies28.K28Z031.datum771.translatedRoot
  t2 := Elkies28.K28Z031.datum772.translatedRoot
  exponent := Elkies28.K28Z031.datum770.exponent
  root0 := Elkies28.K28Z031.datum770.root
  root1 := Elkies28.K28Z031.datum771.root
  root2 := Elkies28.K28Z031.datum772.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79187, by decide⟩ ⟨79188, by decide⟩ ⟨79189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146875) = [(79187, 2), (79188, 2), (79189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum770 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum771 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum772 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum770 (mem395 Elkies28.K28Z031.datum770 hm0) ⟨79187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum771 (mem395 Elkies28.K28Z031.datum771 hm1) ⟨79188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum772 (mem395 Elkies28.K28Z031.datum772 hm2) ⟨79189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146875

namespace Row146876
local instance : Fact (Nat.Prime 1010167) := ⟨Elkies28.K28Z031.datum774.prime⟩
noncomputable def split : SplitData 1010167 where
  t0 := Elkies28.K28Z031.datum774.translatedRoot
  t1 := Elkies28.K28Z031.datum775.translatedRoot
  t2 := Elkies28.K28Z031.datum776.translatedRoot
  exponent := Elkies28.K28Z031.datum774.exponent
  root0 := Elkies28.K28Z031.datum774.root
  root1 := Elkies28.K28Z031.datum775.root
  root2 := Elkies28.K28Z031.datum776.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79191, by decide⟩ ⟨79192, by decide⟩ ⟨79193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146876) = [(79191, 2), (79192, 2), (79193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum774 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum775 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum776 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum774 (mem395 Elkies28.K28Z031.datum774 hm0) ⟨79191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum775 (mem395 Elkies28.K28Z031.datum775 hm1) ⟨79192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum776 (mem395 Elkies28.K28Z031.datum776 hm2) ⟨79193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146876

namespace Row146877
local instance : Fact (Nat.Prime 1010179) := ⟨Elkies28.K28Z031.datum777.prime⟩
noncomputable def split : SplitData 1010179 where
  t0 := Elkies28.K28Z031.datum777.translatedRoot
  t1 := Elkies28.K28Z031.datum778.translatedRoot
  t2 := Elkies28.K28Z031.datum779.translatedRoot
  exponent := Elkies28.K28Z031.datum777.exponent
  root0 := Elkies28.K28Z031.datum777.root
  root1 := Elkies28.K28Z031.datum778.root
  root2 := Elkies28.K28Z031.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79194, by decide⟩ ⟨79195, by decide⟩ ⟨79196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146877) = [(79194, 2), (79195, 2), (79196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum777 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum778 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum779 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum777 (mem395 Elkies28.K28Z031.datum777 hm0) ⟨79194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum778 (mem395 Elkies28.K28Z031.datum778 hm1) ⟨79195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum779 (mem395 Elkies28.K28Z031.datum779 hm2) ⟨79196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146877

namespace Row146878
local instance : Fact (Nat.Prime 1010461) := ⟨Elkies28.K28Z031.datum791.prime⟩
noncomputable def split : SplitData 1010461 where
  t0 := Elkies28.K28Z031.datum791.translatedRoot
  t1 := Elkies28.K28Z031.datum792.translatedRoot
  t2 := Elkies28.K28Z031.datum793.translatedRoot
  exponent := Elkies28.K28Z031.datum791.exponent
  root0 := Elkies28.K28Z031.datum791.root
  root1 := Elkies28.K28Z031.datum792.root
  root2 := Elkies28.K28Z031.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79208, by decide⟩ ⟨79209, by decide⟩ ⟨79210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146878) = [(79208, 2), (79209, 2), (79210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum791 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum792 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum793 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum791 (mem396 Elkies28.K28Z031.datum791 hm0) ⟨79208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum792 (mem396 Elkies28.K28Z031.datum792 hm1) ⟨79209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum793 (mem396 Elkies28.K28Z031.datum793 hm2) ⟨79210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146878

namespace Row146879
local instance : Fact (Nat.Prime 1010467) := ⟨Elkies28.K28Z031.datum794.prime⟩
noncomputable def split : SplitData 1010467 where
  t0 := Elkies28.K28Z031.datum794.translatedRoot
  t1 := Elkies28.K28Z031.datum795.translatedRoot
  t2 := Elkies28.K28Z031.datum796.translatedRoot
  exponent := Elkies28.K28Z031.datum794.exponent
  root0 := Elkies28.K28Z031.datum794.root
  root1 := Elkies28.K28Z031.datum795.root
  root2 := Elkies28.K28Z031.datum796.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79211, by decide⟩ ⟨79212, by decide⟩ ⟨79213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146879) = [(79211, 2), (79212, 2), (79213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum794 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum795 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum796 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum794 (mem396 Elkies28.K28Z031.datum794 hm0) ⟨79211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum795 (mem396 Elkies28.K28Z031.datum795 hm1) ⟨79212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum796 (mem396 Elkies28.K28Z031.datum796 hm2) ⟨79213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146879

namespace Row146880
local instance : Fact (Nat.Prime 1010519) := ⟨Elkies28.K28Z031.datum798.prime⟩
noncomputable def split : SplitData 1010519 where
  t0 := Elkies28.K28Z031.datum798.translatedRoot
  t1 := Elkies28.K28Z031.datum799.translatedRoot
  t2 := Elkies28.K28Z031.datum800.translatedRoot
  exponent := Elkies28.K28Z031.datum798.exponent
  root0 := Elkies28.K28Z031.datum798.root
  root1 := Elkies28.K28Z031.datum799.root
  root2 := Elkies28.K28Z031.datum800.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79215, by decide⟩ ⟨79216, by decide⟩ ⟨79217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146880) = [(79215, 2), (79216, 2), (79217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum798 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum799 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum800 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum798 (mem396 Elkies28.K28Z031.datum798 hm0) ⟨79215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum799 (mem396 Elkies28.K28Z031.datum799 hm1) ⟨79216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum800 (mem396 Elkies28.K28Z031.datum800 hm2) ⟨79217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146880

namespace Row146881
local instance : Fact (Nat.Prime 1010579) := ⟨Elkies28.K28Z031.datum801.prime⟩
noncomputable def split : SplitData 1010579 where
  t0 := Elkies28.K28Z031.datum801.translatedRoot
  t1 := Elkies28.K28Z031.datum802.translatedRoot
  t2 := Elkies28.K28Z031.datum803.translatedRoot
  exponent := Elkies28.K28Z031.datum801.exponent
  root0 := Elkies28.K28Z031.datum801.root
  root1 := Elkies28.K28Z031.datum802.root
  root2 := Elkies28.K28Z031.datum803.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79218, by decide⟩ ⟨79219, by decide⟩ ⟨79220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146881) = [(79218, 2), (79219, 2), (79220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum801 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum802 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum803 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum801 (mem396 Elkies28.K28Z031.datum801 hm0) ⟨79218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum802 (mem396 Elkies28.K28Z031.datum802 hm1) ⟨79219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum803 (mem396 Elkies28.K28Z031.datum803 hm2) ⟨79220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146881

namespace Row146882
local instance : Fact (Nat.Prime 1010687) := ⟨Elkies28.K28Z031.datum809.prime⟩
noncomputable def split : SplitData 1010687 where
  t0 := Elkies28.K28Z031.datum809.translatedRoot
  t1 := Elkies28.K28Z031.datum810.translatedRoot
  t2 := Elkies28.K28Z031.datum811.translatedRoot
  exponent := Elkies28.K28Z031.datum809.exponent
  root0 := Elkies28.K28Z031.datum809.root
  root1 := Elkies28.K28Z031.datum810.root
  root2 := Elkies28.K28Z031.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79226, by decide⟩ ⟨79227, by decide⟩ ⟨79228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146882) = [(79226, 2), (79227, 2), (79228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum809 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum810 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum811 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum809 (mem396 Elkies28.K28Z031.datum809 hm0) ⟨79226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum810 (mem396 Elkies28.K28Z031.datum810 hm1) ⟨79227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum811 (mem396 Elkies28.K28Z031.datum811 hm2) ⟨79228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146882

namespace Row146883
local instance : Fact (Nat.Prime 1010897) := ⟨Elkies28.K28Z031.datum823.prime⟩
noncomputable def split : SplitData 1010897 where
  t0 := Elkies28.K28Z031.datum823.translatedRoot
  t1 := Elkies28.K28Z031.datum824.translatedRoot
  t2 := Elkies28.K28Z031.datum825.translatedRoot
  exponent := Elkies28.K28Z031.datum823.exponent
  root0 := Elkies28.K28Z031.datum823.root
  root1 := Elkies28.K28Z031.datum824.root
  root2 := Elkies28.K28Z031.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79240, by decide⟩ ⟨79241, by decide⟩ ⟨79242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146883) = [(79240, 2), (79241, 2), (79242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum823 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum824 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum825 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum823 (mem396 Elkies28.K28Z031.datum823 hm0) ⟨79240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum824 (mem396 Elkies28.K28Z031.datum824 hm1) ⟨79241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum825 (mem396 Elkies28.K28Z031.datum825 hm2) ⟨79242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146883

namespace Row146884
local instance : Fact (Nat.Prime 1010899) := ⟨Elkies28.K28Z031.datum826.prime⟩
noncomputable def split : SplitData 1010899 where
  t0 := Elkies28.K28Z031.datum826.translatedRoot
  t1 := Elkies28.K28Z031.datum827.translatedRoot
  t2 := Elkies28.K28Z031.datum828.translatedRoot
  exponent := Elkies28.K28Z031.datum826.exponent
  root0 := Elkies28.K28Z031.datum826.root
  root1 := Elkies28.K28Z031.datum827.root
  root2 := Elkies28.K28Z031.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79243, by decide⟩ ⟨79244, by decide⟩ ⟨79245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146884) = [(79243, 2), (79244, 2), (79245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum826 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum827 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum828 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum826 (mem396 Elkies28.K28Z031.datum826 hm0) ⟨79243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum827 (mem396 Elkies28.K28Z031.datum827 hm1) ⟨79244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum828 (mem396 Elkies28.K28Z031.datum828 hm2) ⟨79245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146884

namespace Row146885
local instance : Fact (Nat.Prime 1011079) := ⟨Elkies28.K28Z031.datum835.prime⟩
noncomputable def split : SplitData 1011079 where
  t0 := Elkies28.K28Z031.datum835.translatedRoot
  t1 := Elkies28.K28Z031.datum836.translatedRoot
  t2 := Elkies28.K28Z031.datum837.translatedRoot
  exponent := Elkies28.K28Z031.datum835.exponent
  root0 := Elkies28.K28Z031.datum835.root
  root1 := Elkies28.K28Z031.datum836.root
  root2 := Elkies28.K28Z031.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79252, by decide⟩ ⟨79253, by decide⟩ ⟨79254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146885) = [(79252, 2), (79253, 2), (79254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum835 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum836 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum837 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum835 (mem396 Elkies28.K28Z031.datum835 hm0) ⟨79252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum836 (mem396 Elkies28.K28Z031.datum836 hm1) ⟨79253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum837 (mem396 Elkies28.K28Z031.datum837 hm2) ⟨79254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146885

namespace Row146886
local instance : Fact (Nat.Prime 1011217) := ⟨Elkies28.K28Z031.datum844.prime⟩
noncomputable def split : SplitData 1011217 where
  t0 := Elkies28.K28Z031.datum844.translatedRoot
  t1 := Elkies28.K28Z031.datum845.translatedRoot
  t2 := Elkies28.K28Z031.datum846.translatedRoot
  exponent := Elkies28.K28Z031.datum844.exponent
  root0 := Elkies28.K28Z031.datum844.root
  root1 := Elkies28.K28Z031.datum845.root
  root2 := Elkies28.K28Z031.datum846.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79261, by decide⟩ ⟨79262, by decide⟩ ⟨79263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146886) = [(79261, 2), (79262, 2), (79263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum844 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum845 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum846 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum844 (mem396 Elkies28.K28Z031.datum844 hm0) ⟨79261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum845 (mem396 Elkies28.K28Z031.datum845 hm1) ⟨79262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum846 (mem396 Elkies28.K28Z031.datum846 hm2) ⟨79263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146886

namespace Row146887
local instance : Fact (Nat.Prime 1011271) := ⟨Elkies28.K28Z031.datum849.prime⟩
noncomputable def split : SplitData 1011271 where
  t0 := Elkies28.K28Z031.datum849.translatedRoot
  t1 := Elkies28.K28Z031.datum850.translatedRoot
  t2 := Elkies28.K28Z031.datum851.translatedRoot
  exponent := Elkies28.K28Z031.datum849.exponent
  root0 := Elkies28.K28Z031.datum849.root
  root1 := Elkies28.K28Z031.datum850.root
  root2 := Elkies28.K28Z031.datum851.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79266, by decide⟩ ⟨79267, by decide⟩ ⟨79268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146887) = [(79266, 2), (79267, 2), (79268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum849 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum850 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum851 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum849 (mem396 Elkies28.K28Z031.datum849 hm0) ⟨79266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum850 (mem396 Elkies28.K28Z031.datum850 hm1) ⟨79267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum851 (mem396 Elkies28.K28Z031.datum851 hm2) ⟨79268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146887

namespace Row146888
local instance : Fact (Nat.Prime 1011289) := ⟨Elkies28.K28Z031.datum854.prime⟩
noncomputable def split : SplitData 1011289 where
  t0 := Elkies28.K28Z031.datum854.translatedRoot
  t1 := Elkies28.K28Z031.datum855.translatedRoot
  t2 := Elkies28.K28Z031.datum856.translatedRoot
  exponent := Elkies28.K28Z031.datum854.exponent
  root0 := Elkies28.K28Z031.datum854.root
  root1 := Elkies28.K28Z031.datum855.root
  root2 := Elkies28.K28Z031.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79271, by decide⟩ ⟨79272, by decide⟩ ⟨79273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146888) = [(79271, 2), (79272, 2), (79273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum854 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum855 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum856 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum854 (mem396 Elkies28.K28Z031.datum854 hm0) ⟨79271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum855 (mem396 Elkies28.K28Z031.datum855 hm1) ⟨79272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum856 (mem396 Elkies28.K28Z031.datum856 hm2) ⟨79273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146888

namespace Row146889
local instance : Fact (Nat.Prime 1011583) := ⟨Elkies28.K28Z031.datum868.prime⟩
noncomputable def split : SplitData 1011583 where
  t0 := Elkies28.K28Z031.datum868.translatedRoot
  t1 := Elkies28.K28Z031.datum869.translatedRoot
  t2 := Elkies28.K28Z031.datum870.translatedRoot
  exponent := Elkies28.K28Z031.datum868.exponent
  root0 := Elkies28.K28Z031.datum868.root
  root1 := Elkies28.K28Z031.datum869.root
  root2 := Elkies28.K28Z031.datum870.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79285, by decide⟩ ⟨79286, by decide⟩ ⟨79287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146889) = [(79285, 2), (79286, 2), (79287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum868 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum869 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum870 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum868 (mem396 Elkies28.K28Z031.datum868 hm0) ⟨79285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum869 (mem396 Elkies28.K28Z031.datum869 hm1) ⟨79286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum870 (mem396 Elkies28.K28Z031.datum870 hm2) ⟨79287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146889

namespace Row146890
local instance : Fact (Nat.Prime 1011599) := ⟨Elkies28.K28Z031.datum873.prime⟩
noncomputable def split : SplitData 1011599 where
  t0 := Elkies28.K28Z031.datum873.translatedRoot
  t1 := Elkies28.K28Z031.datum874.translatedRoot
  t2 := Elkies28.K28Z031.datum875.translatedRoot
  exponent := Elkies28.K28Z031.datum873.exponent
  root0 := Elkies28.K28Z031.datum873.root
  root1 := Elkies28.K28Z031.datum874.root
  root2 := Elkies28.K28Z031.datum875.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79290, by decide⟩ ⟨79291, by decide⟩ ⟨79292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146890) = [(79290, 2), (79291, 2), (79292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum873 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum874 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum875 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum873 (mem396 Elkies28.K28Z031.datum873 hm0) ⟨79290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum874 (mem396 Elkies28.K28Z031.datum874 hm1) ⟨79291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum875 (mem396 Elkies28.K28Z031.datum875 hm2) ⟨79292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146890

namespace Row146891
local instance : Fact (Nat.Prime 1011733) := ⟨Elkies28.K28Z031.datum881.prime⟩
noncomputable def split : SplitData 1011733 where
  t0 := Elkies28.K28Z031.datum881.translatedRoot
  t1 := Elkies28.K28Z031.datum882.translatedRoot
  t2 := Elkies28.K28Z031.datum883.translatedRoot
  exponent := Elkies28.K28Z031.datum881.exponent
  root0 := Elkies28.K28Z031.datum881.root
  root1 := Elkies28.K28Z031.datum882.root
  root2 := Elkies28.K28Z031.datum883.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79298, by decide⟩ ⟨79299, by decide⟩ ⟨79300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146891) = [(79298, 2), (79299, 2), (79300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum881 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum882 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum883 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum881 (mem396 Elkies28.K28Z031.datum881 hm0) ⟨79298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum882 (mem396 Elkies28.K28Z031.datum882 hm1) ⟨79299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum883 (mem396 Elkies28.K28Z031.datum883 hm2) ⟨79300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146891

namespace Row146892
local instance : Fact (Nat.Prime 1011779) := ⟨Elkies28.K28Z031.datum886.prime⟩
noncomputable def split : SplitData 1011779 where
  t0 := Elkies28.K28Z031.datum886.translatedRoot
  t1 := Elkies28.K28Z031.datum887.translatedRoot
  t2 := Elkies28.K28Z031.datum888.translatedRoot
  exponent := Elkies28.K28Z031.datum886.exponent
  root0 := Elkies28.K28Z031.datum886.root
  root1 := Elkies28.K28Z031.datum887.root
  root2 := Elkies28.K28Z031.datum888.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79303, by decide⟩ ⟨79304, by decide⟩ ⟨79305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146892) = [(79303, 2), (79304, 2), (79305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum886 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum887 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum888 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum886 (mem396 Elkies28.K28Z031.datum886 hm0) ⟨79303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum887 (mem396 Elkies28.K28Z031.datum887 hm1) ⟨79304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum888 (mem396 Elkies28.K28Z031.datum888 hm2) ⟨79305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146892

namespace Row146893
local instance : Fact (Nat.Prime 1011889) := ⟨Elkies28.K28Z031.datum892.prime⟩
noncomputable def split : SplitData 1011889 where
  t0 := Elkies28.K28Z031.datum892.translatedRoot
  t1 := Elkies28.K28Z031.datum893.translatedRoot
  t2 := Elkies28.K28Z031.datum894.translatedRoot
  exponent := Elkies28.K28Z031.datum892.exponent
  root0 := Elkies28.K28Z031.datum892.root
  root1 := Elkies28.K28Z031.datum893.root
  root2 := Elkies28.K28Z031.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79309, by decide⟩ ⟨79310, by decide⟩ ⟨79311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146893) = [(79309, 2), (79310, 2), (79311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum892 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum893 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum894 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum892 (mem396 Elkies28.K28Z031.datum892 hm0) ⟨79309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum893 (mem396 Elkies28.K28Z031.datum893 hm1) ⟨79310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum894 (mem396 Elkies28.K28Z031.datum894 hm2) ⟨79311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146893

namespace Row146894
local instance : Fact (Nat.Prime 1011947) := ⟨Elkies28.K28Z031.datum897.prime⟩
noncomputable def split : SplitData 1011947 where
  t0 := Elkies28.K28Z031.datum897.translatedRoot
  t1 := Elkies28.K28Z031.datum898.translatedRoot
  t2 := Elkies28.K28Z031.datum899.translatedRoot
  exponent := Elkies28.K28Z031.datum897.exponent
  root0 := Elkies28.K28Z031.datum897.root
  root1 := Elkies28.K28Z031.datum898.root
  root2 := Elkies28.K28Z031.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79314, by decide⟩ ⟨79315, by decide⟩ ⟨79316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146894) = [(79314, 2), (79315, 2), (79316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum897 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum898 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum899 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum897 (mem396 Elkies28.K28Z031.datum897 hm0) ⟨79314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum898 (mem396 Elkies28.K28Z031.datum898 hm1) ⟨79315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum899 (mem396 Elkies28.K28Z031.datum899 hm2) ⟨79316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146894

namespace Row146895
local instance : Fact (Nat.Prime 1012009) := ⟨Elkies28.K28Z031.datum904.prime⟩
noncomputable def split : SplitData 1012009 where
  t0 := Elkies28.K28Z031.datum904.translatedRoot
  t1 := Elkies28.K28Z031.datum905.translatedRoot
  t2 := Elkies28.K28Z031.datum906.translatedRoot
  exponent := Elkies28.K28Z031.datum904.exponent
  root0 := Elkies28.K28Z031.datum904.root
  root1 := Elkies28.K28Z031.datum905.root
  root2 := Elkies28.K28Z031.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79321, by decide⟩ ⟨79322, by decide⟩ ⟨79323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146895) = [(79321, 2), (79322, 2), (79323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum904 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum905 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum906 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum904 (mem396 Elkies28.K28Z031.datum904 hm0) ⟨79321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum905 (mem396 Elkies28.K28Z031.datum905 hm1) ⟨79322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum906 (mem396 Elkies28.K28Z031.datum906 hm2) ⟨79323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146895

namespace Row146896
local instance : Fact (Nat.Prime 1012189) := ⟨Elkies28.K28Z031.datum912.prime⟩
noncomputable def split : SplitData 1012189 where
  t0 := Elkies28.K28Z031.datum912.translatedRoot
  t1 := Elkies28.K28Z031.datum913.translatedRoot
  t2 := Elkies28.K28Z031.datum914.translatedRoot
  exponent := Elkies28.K28Z031.datum912.exponent
  root0 := Elkies28.K28Z031.datum912.root
  root1 := Elkies28.K28Z031.datum913.root
  root2 := Elkies28.K28Z031.datum914.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79329, by decide⟩ ⟨79330, by decide⟩ ⟨79331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146896) = [(79329, 2), (79330, 2), (79331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum912 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum913 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum914 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum912 (mem396 Elkies28.K28Z031.datum912 hm0) ⟨79329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum913 (mem396 Elkies28.K28Z031.datum913 hm1) ⟨79330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum914 (mem396 Elkies28.K28Z031.datum914 hm2) ⟨79331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146896

namespace Row146897
local instance : Fact (Nat.Prime 1012229) := ⟨Elkies28.K28Z031.datum917.prime⟩
noncomputable def split : SplitData 1012229 where
  t0 := Elkies28.K28Z031.datum917.translatedRoot
  t1 := Elkies28.K28Z031.datum918.translatedRoot
  t2 := Elkies28.K28Z031.datum919.translatedRoot
  exponent := Elkies28.K28Z031.datum917.exponent
  root0 := Elkies28.K28Z031.datum917.root
  root1 := Elkies28.K28Z031.datum918.root
  root2 := Elkies28.K28Z031.datum919.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79334, by decide⟩ ⟨79335, by decide⟩ ⟨79336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146897) = [(79334, 2), (79335, 2), (79336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum917 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum918 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum919 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum917 (mem396 Elkies28.K28Z031.datum917 hm0) ⟨79334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum918 (mem396 Elkies28.K28Z031.datum918 hm1) ⟨79335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum919 (mem396 Elkies28.K28Z031.datum919 hm2) ⟨79336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146897

namespace Row146898
local instance : Fact (Nat.Prime 1012259) := ⟨Elkies28.K28Z031.datum921.prime⟩
noncomputable def split : SplitData 1012259 where
  t0 := Elkies28.K28Z031.datum921.translatedRoot
  t1 := Elkies28.K28Z031.datum922.translatedRoot
  t2 := Elkies28.K28Z031.datum923.translatedRoot
  exponent := Elkies28.K28Z031.datum921.exponent
  root0 := Elkies28.K28Z031.datum921.root
  root1 := Elkies28.K28Z031.datum922.root
  root2 := Elkies28.K28Z031.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79338, by decide⟩ ⟨79339, by decide⟩ ⟨79340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146898) = [(79338, 2), (79339, 2), (79340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum921 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum922 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum923 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum921 (mem396 Elkies28.K28Z031.datum921 hm0) ⟨79338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum922 (mem396 Elkies28.K28Z031.datum922 hm1) ⟨79339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum923 (mem396 Elkies28.K28Z031.datum923 hm2) ⟨79340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146898

namespace Row146899
local instance : Fact (Nat.Prime 1012267) := ⟨Elkies28.K28Z031.datum924.prime⟩
noncomputable def split : SplitData 1012267 where
  t0 := Elkies28.K28Z031.datum924.translatedRoot
  t1 := Elkies28.K28Z031.datum925.translatedRoot
  t2 := Elkies28.K28Z031.datum926.translatedRoot
  exponent := Elkies28.K28Z031.datum924.exponent
  root0 := Elkies28.K28Z031.datum924.root
  root1 := Elkies28.K28Z031.datum925.root
  root2 := Elkies28.K28Z031.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79341, by decide⟩ ⟨79342, by decide⟩ ⟨79343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146899) = [(79341, 2), (79342, 2), (79343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum924 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum925 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum926 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum924 (mem396 Elkies28.K28Z031.datum924 hm0) ⟨79341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum925 (mem396 Elkies28.K28Z031.datum925 hm1) ⟨79342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum926 (mem396 Elkies28.K28Z031.datum926 hm2) ⟨79343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146899

namespace Row146900
local instance : Fact (Nat.Prime 1012307) := ⟨Elkies28.K28Z031.datum928.prime⟩
noncomputable def split : SplitData 1012307 where
  t0 := Elkies28.K28Z031.datum928.translatedRoot
  t1 := Elkies28.K28Z031.datum929.translatedRoot
  t2 := Elkies28.K28Z031.datum930.translatedRoot
  exponent := Elkies28.K28Z031.datum928.exponent
  root0 := Elkies28.K28Z031.datum928.root
  root1 := Elkies28.K28Z031.datum929.root
  root2 := Elkies28.K28Z031.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79345, by decide⟩ ⟨79346, by decide⟩ ⟨79347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146900) = [(79345, 2), (79346, 2), (79347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum928 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum929 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum930 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum928 (mem396 Elkies28.K28Z031.datum928 hm0) ⟨79345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum929 (mem396 Elkies28.K28Z031.datum929 hm1) ⟨79346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum930 (mem396 Elkies28.K28Z031.datum930 hm2) ⟨79347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146900

namespace Row146901
local instance : Fact (Nat.Prime 1012369) := ⟨Elkies28.K28Z031.datum931.prime⟩
noncomputable def split : SplitData 1012369 where
  t0 := Elkies28.K28Z031.datum931.translatedRoot
  t1 := Elkies28.K28Z031.datum932.translatedRoot
  t2 := Elkies28.K28Z031.datum933.translatedRoot
  exponent := Elkies28.K28Z031.datum931.exponent
  root0 := Elkies28.K28Z031.datum931.root
  root1 := Elkies28.K28Z031.datum932.root
  root2 := Elkies28.K28Z031.datum933.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79348, by decide⟩ ⟨79349, by decide⟩ ⟨79350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146901) = [(79348, 2), (79349, 2), (79350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum931 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum932 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum933 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum931 (mem396 Elkies28.K28Z031.datum931 hm0) ⟨79348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum932 (mem396 Elkies28.K28Z031.datum932 hm1) ⟨79349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum933 (mem396 Elkies28.K28Z031.datum933 hm2) ⟨79350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146901

namespace Row146902
local instance : Fact (Nat.Prime 1012717) := ⟨Elkies28.K28Z031.datum954.prime⟩
noncomputable def split : SplitData 1012717 where
  t0 := Elkies28.K28Z031.datum954.translatedRoot
  t1 := Elkies28.K28Z031.datum955.translatedRoot
  t2 := Elkies28.K28Z031.datum956.translatedRoot
  exponent := Elkies28.K28Z031.datum954.exponent
  root0 := Elkies28.K28Z031.datum954.root
  root1 := Elkies28.K28Z031.datum955.root
  root2 := Elkies28.K28Z031.datum956.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79371, by decide⟩ ⟨79372, by decide⟩ ⟨79373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146902) = [(79371, 2), (79372, 2), (79373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum954 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum955 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum956 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum954 (mem396 Elkies28.K28Z031.datum954 hm0) ⟨79371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum955 (mem396 Elkies28.K28Z031.datum955 hm1) ⟨79372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum956 (mem396 Elkies28.K28Z031.datum956 hm2) ⟨79373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146902

namespace Row146903
local instance : Fact (Nat.Prime 1012733) := ⟨Elkies28.K28Z031.datum958.prime⟩
noncomputable def split : SplitData 1012733 where
  t0 := Elkies28.K28Z031.datum958.translatedRoot
  t1 := Elkies28.K28Z031.datum959.translatedRoot
  t2 := Elkies28.K28Z031.datum960.translatedRoot
  exponent := Elkies28.K28Z031.datum958.exponent
  root0 := Elkies28.K28Z031.datum958.root
  root1 := Elkies28.K28Z031.datum959.root
  root2 := Elkies28.K28Z031.datum960.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79375, by decide⟩ ⟨79376, by decide⟩ ⟨79377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146903) = [(79375, 2), (79376, 2), (79377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum958 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum959 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum960 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum958 (mem396 Elkies28.K28Z031.datum958 hm0) ⟨79375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum959 (mem396 Elkies28.K28Z031.datum959 hm1) ⟨79376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum960 (mem396 Elkies28.K28Z031.datum960 hm2) ⟨79377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146903

namespace Row146904
local instance : Fact (Nat.Prime 1012811) := ⟨Elkies28.K28Z031.datum963.prime⟩
noncomputable def split : SplitData 1012811 where
  t0 := Elkies28.K28Z031.datum963.translatedRoot
  t1 := Elkies28.K28Z031.datum964.translatedRoot
  t2 := Elkies28.K28Z031.datum965.translatedRoot
  exponent := Elkies28.K28Z031.datum963.exponent
  root0 := Elkies28.K28Z031.datum963.root
  root1 := Elkies28.K28Z031.datum964.root
  root2 := Elkies28.K28Z031.datum965.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79380, by decide⟩ ⟨79381, by decide⟩ ⟨79382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146904) = [(79380, 2), (79381, 2), (79382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum963 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum964 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum965 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum963 (mem396 Elkies28.K28Z031.datum963 hm0) ⟨79380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum964 (mem396 Elkies28.K28Z031.datum964 hm1) ⟨79381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum965 (mem396 Elkies28.K28Z031.datum965 hm2) ⟨79382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146904

namespace Row146905
local instance : Fact (Nat.Prime 1012919) := ⟨Elkies28.K28Z031.datum968.prime⟩
noncomputable def split : SplitData 1012919 where
  t0 := Elkies28.K28Z031.datum968.translatedRoot
  t1 := Elkies28.K28Z031.datum969.translatedRoot
  t2 := Elkies28.K28Z031.datum970.translatedRoot
  exponent := Elkies28.K28Z031.datum968.exponent
  root0 := Elkies28.K28Z031.datum968.root
  root1 := Elkies28.K28Z031.datum969.root
  root2 := Elkies28.K28Z031.datum970.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79385, by decide⟩ ⟨79386, by decide⟩ ⟨79387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146905) = [(79385, 2), (79386, 2), (79387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum968 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum969 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum970 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum968 (mem396 Elkies28.K28Z031.datum968 hm0) ⟨79385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum969 (mem396 Elkies28.K28Z031.datum969 hm1) ⟨79386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum970 (mem396 Elkies28.K28Z031.datum970 hm2) ⟨79387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146905

namespace Row146906
local instance : Fact (Nat.Prime 1012981) := ⟨Elkies28.K28Z031.datum972.prime⟩
noncomputable def split : SplitData 1012981 where
  t0 := Elkies28.K28Z031.datum972.translatedRoot
  t1 := Elkies28.K28Z031.datum973.translatedRoot
  t2 := Elkies28.K28Z031.datum974.translatedRoot
  exponent := Elkies28.K28Z031.datum972.exponent
  root0 := Elkies28.K28Z031.datum972.root
  root1 := Elkies28.K28Z031.datum973.root
  root2 := Elkies28.K28Z031.datum974.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79389, by decide⟩ ⟨79390, by decide⟩ ⟨79391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146906) = [(79389, 2), (79390, 2), (79391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum972 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum973 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum974 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum972 (mem396 Elkies28.K28Z031.datum972 hm0) ⟨79389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum973 (mem396 Elkies28.K28Z031.datum973 hm1) ⟨79390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum974 (mem396 Elkies28.K28Z031.datum974 hm2) ⟨79391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146906

namespace Row146907
local instance : Fact (Nat.Prime 1013063) := ⟨Elkies28.K28Z031.datum979.prime⟩
noncomputable def split : SplitData 1013063 where
  t0 := Elkies28.K28Z031.datum979.translatedRoot
  t1 := Elkies28.K28Z031.datum980.translatedRoot
  t2 := Elkies28.K28Z031.datum981.translatedRoot
  exponent := Elkies28.K28Z031.datum979.exponent
  root0 := Elkies28.K28Z031.datum979.root
  root1 := Elkies28.K28Z031.datum980.root
  root2 := Elkies28.K28Z031.datum981.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79396, by decide⟩ ⟨79397, by decide⟩ ⟨79398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146907) = [(79396, 2), (79397, 2), (79398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum979 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum980 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum981 ∈ Elkies28.K28C396.rawData := by simp [Elkies28.K28C396.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum979 (mem396 Elkies28.K28Z031.datum979 hm0) ⟨79396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum980 (mem396 Elkies28.K28Z031.datum980 hm1) ⟨79397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum981 (mem396 Elkies28.K28Z031.datum981 hm2) ⟨79398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146907

namespace Row146908
local instance : Fact (Nat.Prime 1013291) := ⟨Elkies28.K28Z031.datum985.prime⟩
noncomputable def split : SplitData 1013291 where
  t0 := Elkies28.K28Z031.datum985.translatedRoot
  t1 := Elkies28.K28Z031.datum986.translatedRoot
  t2 := Elkies28.K28Z031.datum987.translatedRoot
  exponent := Elkies28.K28Z031.datum985.exponent
  root0 := Elkies28.K28Z031.datum985.root
  root1 := Elkies28.K28Z031.datum986.root
  root2 := Elkies28.K28Z031.datum987.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79402, by decide⟩ ⟨79403, by decide⟩ ⟨79404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146908) = [(79402, 2), (79403, 2), (79404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum985 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum986 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum987 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum985 (mem397 Elkies28.K28Z031.datum985 hm0) ⟨79402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum986 (mem397 Elkies28.K28Z031.datum986 hm1) ⟨79403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum987 (mem397 Elkies28.K28Z031.datum987 hm2) ⟨79404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146908

namespace Row146909
local instance : Fact (Nat.Prime 1013377) := ⟨Elkies28.K28Z031.datum988.prime⟩
noncomputable def split : SplitData 1013377 where
  t0 := Elkies28.K28Z031.datum988.translatedRoot
  t1 := Elkies28.K28Z031.datum989.translatedRoot
  t2 := Elkies28.K28Z031.datum990.translatedRoot
  exponent := Elkies28.K28Z031.datum988.exponent
  root0 := Elkies28.K28Z031.datum988.root
  root1 := Elkies28.K28Z031.datum989.root
  root2 := Elkies28.K28Z031.datum990.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79405, by decide⟩ ⟨79406, by decide⟩ ⟨79407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146909) = [(79405, 2), (79406, 2), (79407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum988 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum989 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum990 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum988 (mem397 Elkies28.K28Z031.datum988 hm0) ⟨79405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum989 (mem397 Elkies28.K28Z031.datum989 hm1) ⟨79406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum990 (mem397 Elkies28.K28Z031.datum990 hm2) ⟨79407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146909

namespace Row146910
local instance : Fact (Nat.Prime 1013563) := ⟨Elkies28.K28Z031.datum998.prime⟩
noncomputable def split : SplitData 1013563 where
  t0 := Elkies28.K28Z031.datum998.translatedRoot
  t1 := Elkies28.K28Z031.datum999.translatedRoot
  t2 := Elkies28.K28Z032.datum000.translatedRoot
  exponent := Elkies28.K28Z031.datum998.exponent
  root0 := Elkies28.K28Z031.datum998.root
  root1 := Elkies28.K28Z031.datum999.root
  root2 := Elkies28.K28Z032.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79415, by decide⟩ ⟨79416, by decide⟩ ⟨79417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146910) = [(79415, 2), (79416, 2), (79417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum998 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum999 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum000 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum998 (mem397 Elkies28.K28Z031.datum998 hm0) ⟨79415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum999 (mem397 Elkies28.K28Z031.datum999 hm1) ⟨79416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum000 (mem397 Elkies28.K28Z032.datum000 hm2) ⟨79417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146910

namespace Row146911
local instance : Fact (Nat.Prime 1013699) := ⟨Elkies28.K28Z032.datum008.prime⟩
noncomputable def split : SplitData 1013699 where
  t0 := Elkies28.K28Z032.datum008.translatedRoot
  t1 := Elkies28.K28Z032.datum009.translatedRoot
  t2 := Elkies28.K28Z032.datum010.translatedRoot
  exponent := Elkies28.K28Z032.datum008.exponent
  root0 := Elkies28.K28Z032.datum008.root
  root1 := Elkies28.K28Z032.datum009.root
  root2 := Elkies28.K28Z032.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79425, by decide⟩ ⟨79426, by decide⟩ ⟨79427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146911) = [(79425, 2), (79426, 2), (79427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum008 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum009 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum010 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum008 (mem397 Elkies28.K28Z032.datum008 hm0) ⟨79425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum009 (mem397 Elkies28.K28Z032.datum009 hm1) ⟨79426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum010 (mem397 Elkies28.K28Z032.datum010 hm2) ⟨79427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146911

namespace Row146912
local instance : Fact (Nat.Prime 1013711) := ⟨Elkies28.K28Z032.datum011.prime⟩
noncomputable def split : SplitData 1013711 where
  t0 := Elkies28.K28Z032.datum011.translatedRoot
  t1 := Elkies28.K28Z032.datum012.translatedRoot
  t2 := Elkies28.K28Z032.datum013.translatedRoot
  exponent := Elkies28.K28Z032.datum011.exponent
  root0 := Elkies28.K28Z032.datum011.root
  root1 := Elkies28.K28Z032.datum012.root
  root2 := Elkies28.K28Z032.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79428, by decide⟩ ⟨79429, by decide⟩ ⟨79430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146912) = [(79428, 2), (79429, 2), (79430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum011 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum012 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum013 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum011 (mem397 Elkies28.K28Z032.datum011 hm0) ⟨79428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum012 (mem397 Elkies28.K28Z032.datum012 hm1) ⟨79429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum013 (mem397 Elkies28.K28Z032.datum013 hm2) ⟨79430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146912

namespace Row146913
local instance : Fact (Nat.Prime 1013717) := ⟨Elkies28.K28Z032.datum015.prime⟩
noncomputable def split : SplitData 1013717 where
  t0 := Elkies28.K28Z032.datum015.translatedRoot
  t1 := Elkies28.K28Z032.datum016.translatedRoot
  t2 := Elkies28.K28Z032.datum017.translatedRoot
  exponent := Elkies28.K28Z032.datum015.exponent
  root0 := Elkies28.K28Z032.datum015.root
  root1 := Elkies28.K28Z032.datum016.root
  root2 := Elkies28.K28Z032.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79432, by decide⟩ ⟨79433, by decide⟩ ⟨79434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146913) = [(79432, 2), (79433, 2), (79434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum015 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum016 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum017 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum015 (mem397 Elkies28.K28Z032.datum015 hm0) ⟨79432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum016 (mem397 Elkies28.K28Z032.datum016 hm1) ⟨79433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum017 (mem397 Elkies28.K28Z032.datum017 hm2) ⟨79434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146913

namespace Row146914
local instance : Fact (Nat.Prime 1013729) := ⟨Elkies28.K28Z032.datum018.prime⟩
noncomputable def split : SplitData 1013729 where
  t0 := Elkies28.K28Z032.datum018.translatedRoot
  t1 := Elkies28.K28Z032.datum019.translatedRoot
  t2 := Elkies28.K28Z032.datum020.translatedRoot
  exponent := Elkies28.K28Z032.datum018.exponent
  root0 := Elkies28.K28Z032.datum018.root
  root1 := Elkies28.K28Z032.datum019.root
  root2 := Elkies28.K28Z032.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79435, by decide⟩ ⟨79436, by decide⟩ ⟨79437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146914) = [(79435, 2), (79436, 2), (79437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum018 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum019 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum020 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum018 (mem397 Elkies28.K28Z032.datum018 hm0) ⟨79435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum019 (mem397 Elkies28.K28Z032.datum019 hm1) ⟨79436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum020 (mem397 Elkies28.K28Z032.datum020 hm2) ⟨79437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146914

namespace Row146915
local instance : Fact (Nat.Prime 1013839) := ⟨Elkies28.K28Z032.datum023.prime⟩
noncomputable def split : SplitData 1013839 where
  t0 := Elkies28.K28Z032.datum023.translatedRoot
  t1 := Elkies28.K28Z032.datum024.translatedRoot
  t2 := Elkies28.K28Z032.datum025.translatedRoot
  exponent := Elkies28.K28Z032.datum023.exponent
  root0 := Elkies28.K28Z032.datum023.root
  root1 := Elkies28.K28Z032.datum024.root
  root2 := Elkies28.K28Z032.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79440, by decide⟩ ⟨79441, by decide⟩ ⟨79442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146915) = [(79440, 2), (79441, 2), (79442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum023 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum024 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum025 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum023 (mem397 Elkies28.K28Z032.datum023 hm0) ⟨79440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum024 (mem397 Elkies28.K28Z032.datum024 hm1) ⟨79441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum025 (mem397 Elkies28.K28Z032.datum025 hm2) ⟨79442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146915

namespace Row146916
local instance : Fact (Nat.Prime 1013893) := ⟨Elkies28.K28Z032.datum029.prime⟩
noncomputable def split : SplitData 1013893 where
  t0 := Elkies28.K28Z032.datum029.translatedRoot
  t1 := Elkies28.K28Z032.datum030.translatedRoot
  t2 := Elkies28.K28Z032.datum031.translatedRoot
  exponent := Elkies28.K28Z032.datum029.exponent
  root0 := Elkies28.K28Z032.datum029.root
  root1 := Elkies28.K28Z032.datum030.root
  root2 := Elkies28.K28Z032.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79446, by decide⟩ ⟨79447, by decide⟩ ⟨79448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146916) = [(79446, 2), (79447, 2), (79448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum029 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum030 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum031 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum029 (mem397 Elkies28.K28Z032.datum029 hm0) ⟨79446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum030 (mem397 Elkies28.K28Z032.datum030 hm1) ⟨79447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum031 (mem397 Elkies28.K28Z032.datum031 hm2) ⟨79448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146916

namespace Row146917
local instance : Fact (Nat.Prime 1014007) := ⟨Elkies28.K28Z032.datum036.prime⟩
noncomputable def split : SplitData 1014007 where
  t0 := Elkies28.K28Z032.datum036.translatedRoot
  t1 := Elkies28.K28Z032.datum037.translatedRoot
  t2 := Elkies28.K28Z032.datum038.translatedRoot
  exponent := Elkies28.K28Z032.datum036.exponent
  root0 := Elkies28.K28Z032.datum036.root
  root1 := Elkies28.K28Z032.datum037.root
  root2 := Elkies28.K28Z032.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79453, by decide⟩ ⟨79454, by decide⟩ ⟨79455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146917) = [(79453, 2), (79454, 2), (79455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum036 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum037 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum038 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum036 (mem397 Elkies28.K28Z032.datum036 hm0) ⟨79453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum037 (mem397 Elkies28.K28Z032.datum037 hm1) ⟨79454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum038 (mem397 Elkies28.K28Z032.datum038 hm2) ⟨79455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146917

namespace Row146918
local instance : Fact (Nat.Prime 1014037) := ⟨Elkies28.K28Z032.datum040.prime⟩
noncomputable def split : SplitData 1014037 where
  t0 := Elkies28.K28Z032.datum040.translatedRoot
  t1 := Elkies28.K28Z032.datum041.translatedRoot
  t2 := Elkies28.K28Z032.datum042.translatedRoot
  exponent := Elkies28.K28Z032.datum040.exponent
  root0 := Elkies28.K28Z032.datum040.root
  root1 := Elkies28.K28Z032.datum041.root
  root2 := Elkies28.K28Z032.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79457, by decide⟩ ⟨79458, by decide⟩ ⟨79459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146918) = [(79457, 2), (79458, 2), (79459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum040 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum041 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum042 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum040 (mem397 Elkies28.K28Z032.datum040 hm0) ⟨79457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum041 (mem397 Elkies28.K28Z032.datum041 hm1) ⟨79458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum042 (mem397 Elkies28.K28Z032.datum042 hm2) ⟨79459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146918

namespace Row146919
local instance : Fact (Nat.Prime 1014113) := ⟨Elkies28.K28Z032.datum044.prime⟩
noncomputable def split : SplitData 1014113 where
  t0 := Elkies28.K28Z032.datum044.translatedRoot
  t1 := Elkies28.K28Z032.datum045.translatedRoot
  t2 := Elkies28.K28Z032.datum046.translatedRoot
  exponent := Elkies28.K28Z032.datum044.exponent
  root0 := Elkies28.K28Z032.datum044.root
  root1 := Elkies28.K28Z032.datum045.root
  root2 := Elkies28.K28Z032.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79461, by decide⟩ ⟨79462, by decide⟩ ⟨79463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146919) = [(79461, 2), (79462, 2), (79463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum044 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum045 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum046 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum044 (mem397 Elkies28.K28Z032.datum044 hm0) ⟨79461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum045 (mem397 Elkies28.K28Z032.datum045 hm1) ⟨79462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum046 (mem397 Elkies28.K28Z032.datum046 hm2) ⟨79463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146919

namespace Row146920
local instance : Fact (Nat.Prime 1014149) := ⟨Elkies28.K28Z032.datum049.prime⟩
noncomputable def split : SplitData 1014149 where
  t0 := Elkies28.K28Z032.datum049.translatedRoot
  t1 := Elkies28.K28Z032.datum050.translatedRoot
  t2 := Elkies28.K28Z032.datum051.translatedRoot
  exponent := Elkies28.K28Z032.datum049.exponent
  root0 := Elkies28.K28Z032.datum049.root
  root1 := Elkies28.K28Z032.datum050.root
  root2 := Elkies28.K28Z032.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79466, by decide⟩ ⟨79467, by decide⟩ ⟨79468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146920) = [(79466, 2), (79467, 2), (79468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum049 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum050 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum051 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum049 (mem397 Elkies28.K28Z032.datum049 hm0) ⟨79466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum050 (mem397 Elkies28.K28Z032.datum050 hm1) ⟨79467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum051 (mem397 Elkies28.K28Z032.datum051 hm2) ⟨79468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146920

namespace Row146921
local instance : Fact (Nat.Prime 1014287) := ⟨Elkies28.K28Z032.datum057.prime⟩
noncomputable def split : SplitData 1014287 where
  t0 := Elkies28.K28Z032.datum057.translatedRoot
  t1 := Elkies28.K28Z032.datum058.translatedRoot
  t2 := Elkies28.K28Z032.datum059.translatedRoot
  exponent := Elkies28.K28Z032.datum057.exponent
  root0 := Elkies28.K28Z032.datum057.root
  root1 := Elkies28.K28Z032.datum058.root
  root2 := Elkies28.K28Z032.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79474, by decide⟩ ⟨79475, by decide⟩ ⟨79476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146921) = [(79474, 2), (79475, 2), (79476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum057 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum058 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum059 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum057 (mem397 Elkies28.K28Z032.datum057 hm0) ⟨79474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum058 (mem397 Elkies28.K28Z032.datum058 hm1) ⟨79475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum059 (mem397 Elkies28.K28Z032.datum059 hm2) ⟨79476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146921

namespace Row146922
local instance : Fact (Nat.Prime 1014317) := ⟨Elkies28.K28Z032.datum060.prime⟩
noncomputable def split : SplitData 1014317 where
  t0 := Elkies28.K28Z032.datum060.translatedRoot
  t1 := Elkies28.K28Z032.datum061.translatedRoot
  t2 := Elkies28.K28Z032.datum062.translatedRoot
  exponent := Elkies28.K28Z032.datum060.exponent
  root0 := Elkies28.K28Z032.datum060.root
  root1 := Elkies28.K28Z032.datum061.root
  root2 := Elkies28.K28Z032.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79477, by decide⟩ ⟨79478, by decide⟩ ⟨79479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146922) = [(79477, 2), (79478, 2), (79479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum060 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum061 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum062 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum060 (mem397 Elkies28.K28Z032.datum060 hm0) ⟨79477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum061 (mem397 Elkies28.K28Z032.datum061 hm1) ⟨79478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum062 (mem397 Elkies28.K28Z032.datum062 hm2) ⟨79479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146922

namespace Row146923
local instance : Fact (Nat.Prime 1014319) := ⟨Elkies28.K28Z032.datum063.prime⟩
noncomputable def split : SplitData 1014319 where
  t0 := Elkies28.K28Z032.datum063.translatedRoot
  t1 := Elkies28.K28Z032.datum064.translatedRoot
  t2 := Elkies28.K28Z032.datum065.translatedRoot
  exponent := Elkies28.K28Z032.datum063.exponent
  root0 := Elkies28.K28Z032.datum063.root
  root1 := Elkies28.K28Z032.datum064.root
  root2 := Elkies28.K28Z032.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79480, by decide⟩ ⟨79481, by decide⟩ ⟨79482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146923) = [(79480, 2), (79481, 2), (79482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum063 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum064 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum065 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum063 (mem397 Elkies28.K28Z032.datum063 hm0) ⟨79480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum064 (mem397 Elkies28.K28Z032.datum064 hm1) ⟨79481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum065 (mem397 Elkies28.K28Z032.datum065 hm2) ⟨79482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146923

namespace Row146924
local instance : Fact (Nat.Prime 1014539) := ⟨Elkies28.K28Z032.datum075.prime⟩
noncomputable def split : SplitData 1014539 where
  t0 := Elkies28.K28Z032.datum075.translatedRoot
  t1 := Elkies28.K28Z032.datum076.translatedRoot
  t2 := Elkies28.K28Z032.datum077.translatedRoot
  exponent := Elkies28.K28Z032.datum075.exponent
  root0 := Elkies28.K28Z032.datum075.root
  root1 := Elkies28.K28Z032.datum076.root
  root2 := Elkies28.K28Z032.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79492, by decide⟩ ⟨79493, by decide⟩ ⟨79494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146924) = [(79492, 2), (79493, 2), (79494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum075 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum076 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum077 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum075 (mem397 Elkies28.K28Z032.datum075 hm0) ⟨79492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum076 (mem397 Elkies28.K28Z032.datum076 hm1) ⟨79493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum077 (mem397 Elkies28.K28Z032.datum077 hm2) ⟨79494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146924

namespace Row146925
local instance : Fact (Nat.Prime 1014547) := ⟨Elkies28.K28Z032.datum078.prime⟩
noncomputable def split : SplitData 1014547 where
  t0 := Elkies28.K28Z032.datum078.translatedRoot
  t1 := Elkies28.K28Z032.datum079.translatedRoot
  t2 := Elkies28.K28Z032.datum080.translatedRoot
  exponent := Elkies28.K28Z032.datum078.exponent
  root0 := Elkies28.K28Z032.datum078.root
  root1 := Elkies28.K28Z032.datum079.root
  root2 := Elkies28.K28Z032.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79495, by decide⟩ ⟨79496, by decide⟩ ⟨79497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146925) = [(79495, 2), (79496, 2), (79497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum078 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum079 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum080 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum078 (mem397 Elkies28.K28Z032.datum078 hm0) ⟨79495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum079 (mem397 Elkies28.K28Z032.datum079 hm1) ⟨79496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum080 (mem397 Elkies28.K28Z032.datum080 hm2) ⟨79497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146925

namespace Row146926
local instance : Fact (Nat.Prime 1014571) := ⟨Elkies28.K28Z032.datum081.prime⟩
noncomputable def split : SplitData 1014571 where
  t0 := Elkies28.K28Z032.datum081.translatedRoot
  t1 := Elkies28.K28Z032.datum082.translatedRoot
  t2 := Elkies28.K28Z032.datum083.translatedRoot
  exponent := Elkies28.K28Z032.datum081.exponent
  root0 := Elkies28.K28Z032.datum081.root
  root1 := Elkies28.K28Z032.datum082.root
  root2 := Elkies28.K28Z032.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79498, by decide⟩ ⟨79499, by decide⟩ ⟨79500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146926) = [(79498, 2), (79499, 2), (79500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum081 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum082 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum083 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum081 (mem397 Elkies28.K28Z032.datum081 hm0) ⟨79498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum082 (mem397 Elkies28.K28Z032.datum082 hm1) ⟨79499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum083 (mem397 Elkies28.K28Z032.datum083 hm2) ⟨79500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146926

namespace Row146927
local instance : Fact (Nat.Prime 1014833) := ⟨Elkies28.K28Z032.datum095.prime⟩
noncomputable def split : SplitData 1014833 where
  t0 := Elkies28.K28Z032.datum095.translatedRoot
  t1 := Elkies28.K28Z032.datum096.translatedRoot
  t2 := Elkies28.K28Z032.datum097.translatedRoot
  exponent := Elkies28.K28Z032.datum095.exponent
  root0 := Elkies28.K28Z032.datum095.root
  root1 := Elkies28.K28Z032.datum096.root
  root2 := Elkies28.K28Z032.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79512, by decide⟩ ⟨79513, by decide⟩ ⟨79514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146927) = [(79512, 2), (79513, 2), (79514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum095 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum096 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum097 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum095 (mem397 Elkies28.K28Z032.datum095 hm0) ⟨79512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum096 (mem397 Elkies28.K28Z032.datum096 hm1) ⟨79513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum097 (mem397 Elkies28.K28Z032.datum097 hm2) ⟨79514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146927

namespace Row146928
local instance : Fact (Nat.Prime 1014887) := ⟨Elkies28.K28Z032.datum099.prime⟩
noncomputable def split : SplitData 1014887 where
  t0 := Elkies28.K28Z032.datum099.translatedRoot
  t1 := Elkies28.K28Z032.datum100.translatedRoot
  t2 := Elkies28.K28Z032.datum101.translatedRoot
  exponent := Elkies28.K28Z032.datum099.exponent
  root0 := Elkies28.K28Z032.datum099.root
  root1 := Elkies28.K28Z032.datum100.root
  root2 := Elkies28.K28Z032.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79516, by decide⟩ ⟨79517, by decide⟩ ⟨79518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146928) = [(79516, 2), (79517, 2), (79518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum099 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum100 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum101 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum099 (mem397 Elkies28.K28Z032.datum099 hm0) ⟨79516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum100 (mem397 Elkies28.K28Z032.datum100 hm1) ⟨79517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum101 (mem397 Elkies28.K28Z032.datum101 hm2) ⟨79518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146928

namespace Row146929
local instance : Fact (Nat.Prime 1014953) := ⟨Elkies28.K28Z032.datum103.prime⟩
noncomputable def split : SplitData 1014953 where
  t0 := Elkies28.K28Z032.datum103.translatedRoot
  t1 := Elkies28.K28Z032.datum104.translatedRoot
  t2 := Elkies28.K28Z032.datum105.translatedRoot
  exponent := Elkies28.K28Z032.datum103.exponent
  root0 := Elkies28.K28Z032.datum103.root
  root1 := Elkies28.K28Z032.datum104.root
  root2 := Elkies28.K28Z032.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79520, by decide⟩ ⟨79521, by decide⟩ ⟨79522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146929) = [(79520, 2), (79521, 2), (79522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum103 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum104 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum105 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum103 (mem397 Elkies28.K28Z032.datum103 hm0) ⟨79520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum104 (mem397 Elkies28.K28Z032.datum104 hm1) ⟨79521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum105 (mem397 Elkies28.K28Z032.datum105 hm2) ⟨79522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146929

namespace Row146930
local instance : Fact (Nat.Prime 1015057) := ⟨Elkies28.K28Z032.datum110.prime⟩
noncomputable def split : SplitData 1015057 where
  t0 := Elkies28.K28Z032.datum110.translatedRoot
  t1 := Elkies28.K28Z032.datum111.translatedRoot
  t2 := Elkies28.K28Z032.datum112.translatedRoot
  exponent := Elkies28.K28Z032.datum110.exponent
  root0 := Elkies28.K28Z032.datum110.root
  root1 := Elkies28.K28Z032.datum111.root
  root2 := Elkies28.K28Z032.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79527, by decide⟩ ⟨79528, by decide⟩ ⟨79529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146930) = [(79527, 2), (79528, 2), (79529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum110 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum111 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum112 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum110 (mem397 Elkies28.K28Z032.datum110 hm0) ⟨79527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum111 (mem397 Elkies28.K28Z032.datum111 hm1) ⟨79528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum112 (mem397 Elkies28.K28Z032.datum112 hm2) ⟨79529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146930

namespace Row146931
local instance : Fact (Nat.Prime 1015067) := ⟨Elkies28.K28Z032.datum113.prime⟩
noncomputable def split : SplitData 1015067 where
  t0 := Elkies28.K28Z032.datum113.translatedRoot
  t1 := Elkies28.K28Z032.datum114.translatedRoot
  t2 := Elkies28.K28Z032.datum115.translatedRoot
  exponent := Elkies28.K28Z032.datum113.exponent
  root0 := Elkies28.K28Z032.datum113.root
  root1 := Elkies28.K28Z032.datum114.root
  root2 := Elkies28.K28Z032.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79530, by decide⟩ ⟨79531, by decide⟩ ⟨79532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146931) = [(79530, 2), (79531, 2), (79532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum113 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum114 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum115 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum113 (mem397 Elkies28.K28Z032.datum113 hm0) ⟨79530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum114 (mem397 Elkies28.K28Z032.datum114 hm1) ⟨79531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum115 (mem397 Elkies28.K28Z032.datum115 hm2) ⟨79532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146931

namespace Row146932
local instance : Fact (Nat.Prime 1015139) := ⟨Elkies28.K28Z032.datum120.prime⟩
noncomputable def split : SplitData 1015139 where
  t0 := Elkies28.K28Z032.datum120.translatedRoot
  t1 := Elkies28.K28Z032.datum121.translatedRoot
  t2 := Elkies28.K28Z032.datum122.translatedRoot
  exponent := Elkies28.K28Z032.datum120.exponent
  root0 := Elkies28.K28Z032.datum120.root
  root1 := Elkies28.K28Z032.datum121.root
  root2 := Elkies28.K28Z032.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79537, by decide⟩ ⟨79538, by decide⟩ ⟨79539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146932) = [(79537, 2), (79538, 2), (79539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum120 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum121 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum122 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum120 (mem397 Elkies28.K28Z032.datum120 hm0) ⟨79537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum121 (mem397 Elkies28.K28Z032.datum121 hm1) ⟨79538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum122 (mem397 Elkies28.K28Z032.datum122 hm2) ⟨79539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146932

namespace Row146933
local instance : Fact (Nat.Prime 1015207) := ⟨Elkies28.K28Z032.datum126.prime⟩
noncomputable def split : SplitData 1015207 where
  t0 := Elkies28.K28Z032.datum126.translatedRoot
  t1 := Elkies28.K28Z032.datum127.translatedRoot
  t2 := Elkies28.K28Z032.datum128.translatedRoot
  exponent := Elkies28.K28Z032.datum126.exponent
  root0 := Elkies28.K28Z032.datum126.root
  root1 := Elkies28.K28Z032.datum127.root
  root2 := Elkies28.K28Z032.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79543, by decide⟩ ⟨79544, by decide⟩ ⟨79545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146933) = [(79543, 2), (79544, 2), (79545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum126 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum127 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum128 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum126 (mem397 Elkies28.K28Z032.datum126 hm0) ⟨79543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum127 (mem397 Elkies28.K28Z032.datum127 hm1) ⟨79544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum128 (mem397 Elkies28.K28Z032.datum128 hm2) ⟨79545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146933

namespace Row146934
local instance : Fact (Nat.Prime 1015309) := ⟨Elkies28.K28Z032.datum129.prime⟩
noncomputable def split : SplitData 1015309 where
  t0 := Elkies28.K28Z032.datum129.translatedRoot
  t1 := Elkies28.K28Z032.datum130.translatedRoot
  t2 := Elkies28.K28Z032.datum131.translatedRoot
  exponent := Elkies28.K28Z032.datum129.exponent
  root0 := Elkies28.K28Z032.datum129.root
  root1 := Elkies28.K28Z032.datum130.root
  root2 := Elkies28.K28Z032.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79546, by decide⟩ ⟨79547, by decide⟩ ⟨79548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146934) = [(79546, 2), (79547, 2), (79548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum129 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum130 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum131 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum129 (mem397 Elkies28.K28Z032.datum129 hm0) ⟨79546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum130 (mem397 Elkies28.K28Z032.datum130 hm1) ⟨79547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum131 (mem397 Elkies28.K28Z032.datum131 hm2) ⟨79548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146934

namespace Row146935
local instance : Fact (Nat.Prime 1015349) := ⟨Elkies28.K28Z032.datum132.prime⟩
noncomputable def split : SplitData 1015349 where
  t0 := Elkies28.K28Z032.datum132.translatedRoot
  t1 := Elkies28.K28Z032.datum133.translatedRoot
  t2 := Elkies28.K28Z032.datum134.translatedRoot
  exponent := Elkies28.K28Z032.datum132.exponent
  root0 := Elkies28.K28Z032.datum132.root
  root1 := Elkies28.K28Z032.datum133.root
  root2 := Elkies28.K28Z032.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79549, by decide⟩ ⟨79550, by decide⟩ ⟨79551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146935) = [(79549, 2), (79550, 2), (79551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum132 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum133 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum134 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum132 (mem397 Elkies28.K28Z032.datum132 hm0) ⟨79549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum133 (mem397 Elkies28.K28Z032.datum133 hm1) ⟨79550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum134 (mem397 Elkies28.K28Z032.datum134 hm2) ⟨79551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146935

namespace Row146936
local instance : Fact (Nat.Prime 1015369) := ⟨Elkies28.K28Z032.datum137.prime⟩
noncomputable def split : SplitData 1015369 where
  t0 := Elkies28.K28Z032.datum137.translatedRoot
  t1 := Elkies28.K28Z032.datum138.translatedRoot
  t2 := Elkies28.K28Z032.datum139.translatedRoot
  exponent := Elkies28.K28Z032.datum137.exponent
  root0 := Elkies28.K28Z032.datum137.root
  root1 := Elkies28.K28Z032.datum138.root
  root2 := Elkies28.K28Z032.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79554, by decide⟩ ⟨79555, by decide⟩ ⟨79556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146936) = [(79554, 2), (79555, 2), (79556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum137 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum138 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum139 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum137 (mem397 Elkies28.K28Z032.datum137 hm0) ⟨79554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum138 (mem397 Elkies28.K28Z032.datum138 hm1) ⟨79555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum139 (mem397 Elkies28.K28Z032.datum139 hm2) ⟨79556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146936

namespace Row146937
local instance : Fact (Nat.Prime 1015459) := ⟨Elkies28.K28Z032.datum144.prime⟩
noncomputable def split : SplitData 1015459 where
  t0 := Elkies28.K28Z032.datum144.translatedRoot
  t1 := Elkies28.K28Z032.datum145.translatedRoot
  t2 := Elkies28.K28Z032.datum146.translatedRoot
  exponent := Elkies28.K28Z032.datum144.exponent
  root0 := Elkies28.K28Z032.datum144.root
  root1 := Elkies28.K28Z032.datum145.root
  root2 := Elkies28.K28Z032.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79561, by decide⟩ ⟨79562, by decide⟩ ⟨79563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146937) = [(79561, 2), (79562, 2), (79563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum144 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum145 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum146 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum144 (mem397 Elkies28.K28Z032.datum144 hm0) ⟨79561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum145 (mem397 Elkies28.K28Z032.datum145 hm1) ⟨79562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum146 (mem397 Elkies28.K28Z032.datum146 hm2) ⟨79563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146937

namespace Row146938
local instance : Fact (Nat.Prime 1015523) := ⟨Elkies28.K28Z032.datum151.prime⟩
noncomputable def split : SplitData 1015523 where
  t0 := Elkies28.K28Z032.datum151.translatedRoot
  t1 := Elkies28.K28Z032.datum152.translatedRoot
  t2 := Elkies28.K28Z032.datum153.translatedRoot
  exponent := Elkies28.K28Z032.datum151.exponent
  root0 := Elkies28.K28Z032.datum151.root
  root1 := Elkies28.K28Z032.datum152.root
  root2 := Elkies28.K28Z032.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79568, by decide⟩ ⟨79569, by decide⟩ ⟨79570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146938) = [(79568, 2), (79569, 2), (79570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum151 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum152 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum153 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum151 (mem397 Elkies28.K28Z032.datum151 hm0) ⟨79568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum152 (mem397 Elkies28.K28Z032.datum152 hm1) ⟨79569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum153 (mem397 Elkies28.K28Z032.datum153 hm2) ⟨79570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146938

namespace Row146939
local instance : Fact (Nat.Prime 1015541) := ⟨Elkies28.K28Z032.datum154.prime⟩
noncomputable def split : SplitData 1015541 where
  t0 := Elkies28.K28Z032.datum154.translatedRoot
  t1 := Elkies28.K28Z032.datum155.translatedRoot
  t2 := Elkies28.K28Z032.datum156.translatedRoot
  exponent := Elkies28.K28Z032.datum154.exponent
  root0 := Elkies28.K28Z032.datum154.root
  root1 := Elkies28.K28Z032.datum155.root
  root2 := Elkies28.K28Z032.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79571, by decide⟩ ⟨79572, by decide⟩ ⟨79573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146939) = [(79571, 2), (79572, 2), (79573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum154 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum155 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum156 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum154 (mem397 Elkies28.K28Z032.datum154 hm0) ⟨79571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum155 (mem397 Elkies28.K28Z032.datum155 hm1) ⟨79572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum156 (mem397 Elkies28.K28Z032.datum156 hm2) ⟨79573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146939

namespace Row146940
local instance : Fact (Nat.Prime 1015813) := ⟨Elkies28.K28Z032.datum169.prime⟩
noncomputable def split : SplitData 1015813 where
  t0 := Elkies28.K28Z032.datum169.translatedRoot
  t1 := Elkies28.K28Z032.datum170.translatedRoot
  t2 := Elkies28.K28Z032.datum171.translatedRoot
  exponent := Elkies28.K28Z032.datum169.exponent
  root0 := Elkies28.K28Z032.datum169.root
  root1 := Elkies28.K28Z032.datum170.root
  root2 := Elkies28.K28Z032.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79586, by decide⟩ ⟨79587, by decide⟩ ⟨79588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146940) = [(79586, 2), (79587, 2), (79588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum169 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum170 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum171 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum169 (mem397 Elkies28.K28Z032.datum169 hm0) ⟨79586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum170 (mem397 Elkies28.K28Z032.datum170 hm1) ⟨79587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum171 (mem397 Elkies28.K28Z032.datum171 hm2) ⟨79588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146940

namespace Row146941
local instance : Fact (Nat.Prime 1015919) := ⟨Elkies28.K28Z032.datum179.prime⟩
noncomputable def split : SplitData 1015919 where
  t0 := Elkies28.K28Z032.datum179.translatedRoot
  t1 := Elkies28.K28Z032.datum180.translatedRoot
  t2 := Elkies28.K28Z032.datum181.translatedRoot
  exponent := Elkies28.K28Z032.datum179.exponent
  root0 := Elkies28.K28Z032.datum179.root
  root1 := Elkies28.K28Z032.datum180.root
  root2 := Elkies28.K28Z032.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79596, by decide⟩ ⟨79597, by decide⟩ ⟨79598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146941) = [(79596, 2), (79597, 2), (79598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum179 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum180 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum181 ∈ Elkies28.K28C397.rawData := by simp [Elkies28.K28C397.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum179 (mem397 Elkies28.K28Z032.datum179 hm0) ⟨79596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum180 (mem397 Elkies28.K28Z032.datum180 hm1) ⟨79597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum181 (mem397 Elkies28.K28Z032.datum181 hm2) ⟨79598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146941

namespace Row146942
local instance : Fact (Nat.Prime 1015981) := ⟨Elkies28.K28Z032.datum183.prime⟩
noncomputable def split : SplitData 1015981 where
  t0 := Elkies28.K28Z032.datum183.translatedRoot
  t1 := Elkies28.K28Z032.datum184.translatedRoot
  t2 := Elkies28.K28Z032.datum185.translatedRoot
  exponent := Elkies28.K28Z032.datum183.exponent
  root0 := Elkies28.K28Z032.datum183.root
  root1 := Elkies28.K28Z032.datum184.root
  root2 := Elkies28.K28Z032.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79600, by decide⟩ ⟨79601, by decide⟩ ⟨79602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146942) = [(79600, 2), (79601, 2), (79602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum183 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum184 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum185 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum183 (mem398 Elkies28.K28Z032.datum183 hm0) ⟨79600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum184 (mem398 Elkies28.K28Z032.datum184 hm1) ⟨79601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum185 (mem398 Elkies28.K28Z032.datum185 hm2) ⟨79602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146942

namespace Row146943
local instance : Fact (Nat.Prime 1016023) := ⟨Elkies28.K28Z032.datum187.prime⟩
noncomputable def split : SplitData 1016023 where
  t0 := Elkies28.K28Z032.datum187.translatedRoot
  t1 := Elkies28.K28Z032.datum188.translatedRoot
  t2 := Elkies28.K28Z032.datum189.translatedRoot
  exponent := Elkies28.K28Z032.datum187.exponent
  root0 := Elkies28.K28Z032.datum187.root
  root1 := Elkies28.K28Z032.datum188.root
  root2 := Elkies28.K28Z032.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79604, by decide⟩ ⟨79605, by decide⟩ ⟨79606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146943) = [(79604, 2), (79605, 2), (79606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum187 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum188 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum189 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum187 (mem398 Elkies28.K28Z032.datum187 hm0) ⟨79604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum188 (mem398 Elkies28.K28Z032.datum188 hm1) ⟨79605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum189 (mem398 Elkies28.K28Z032.datum189 hm2) ⟨79606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146943

namespace Row146944
local instance : Fact (Nat.Prime 1016137) := ⟨Elkies28.K28Z032.datum195.prime⟩
noncomputable def split : SplitData 1016137 where
  t0 := Elkies28.K28Z032.datum195.translatedRoot
  t1 := Elkies28.K28Z032.datum196.translatedRoot
  t2 := Elkies28.K28Z032.datum197.translatedRoot
  exponent := Elkies28.K28Z032.datum195.exponent
  root0 := Elkies28.K28Z032.datum195.root
  root1 := Elkies28.K28Z032.datum196.root
  root2 := Elkies28.K28Z032.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79612, by decide⟩ ⟨79613, by decide⟩ ⟨79614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146944) = [(79612, 2), (79613, 2), (79614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum195 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum196 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum197 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum195 (mem398 Elkies28.K28Z032.datum195 hm0) ⟨79612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum196 (mem398 Elkies28.K28Z032.datum196 hm1) ⟨79613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum197 (mem398 Elkies28.K28Z032.datum197 hm2) ⟨79614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146944

namespace Row146945
local instance : Fact (Nat.Prime 1016143) := ⟨Elkies28.K28Z032.datum198.prime⟩
noncomputable def split : SplitData 1016143 where
  t0 := Elkies28.K28Z032.datum198.translatedRoot
  t1 := Elkies28.K28Z032.datum199.translatedRoot
  t2 := Elkies28.K28Z032.datum200.translatedRoot
  exponent := Elkies28.K28Z032.datum198.exponent
  root0 := Elkies28.K28Z032.datum198.root
  root1 := Elkies28.K28Z032.datum199.root
  root2 := Elkies28.K28Z032.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79615, by decide⟩ ⟨79616, by decide⟩ ⟨79617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146945) = [(79615, 2), (79616, 2), (79617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum198 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum199 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum200 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum198 (mem398 Elkies28.K28Z032.datum198 hm0) ⟨79615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum199 (mem398 Elkies28.K28Z032.datum199 hm1) ⟨79616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum200 (mem398 Elkies28.K28Z032.datum200 hm2) ⟨79617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146945

namespace Row146946
local instance : Fact (Nat.Prime 1016339) := ⟨Elkies28.K28Z032.datum208.prime⟩
noncomputable def split : SplitData 1016339 where
  t0 := Elkies28.K28Z032.datum208.translatedRoot
  t1 := Elkies28.K28Z032.datum209.translatedRoot
  t2 := Elkies28.K28Z032.datum210.translatedRoot
  exponent := Elkies28.K28Z032.datum208.exponent
  root0 := Elkies28.K28Z032.datum208.root
  root1 := Elkies28.K28Z032.datum209.root
  root2 := Elkies28.K28Z032.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79625, by decide⟩ ⟨79626, by decide⟩ ⟨79627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146946) = [(79625, 2), (79626, 2), (79627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum208 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum209 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum210 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum208 (mem398 Elkies28.K28Z032.datum208 hm0) ⟨79625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum209 (mem398 Elkies28.K28Z032.datum209 hm1) ⟨79626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum210 (mem398 Elkies28.K28Z032.datum210 hm2) ⟨79627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146946

namespace Row146947
local instance : Fact (Nat.Prime 1016401) := ⟨Elkies28.K28Z032.datum216.prime⟩
noncomputable def split : SplitData 1016401 where
  t0 := Elkies28.K28Z032.datum216.translatedRoot
  t1 := Elkies28.K28Z032.datum217.translatedRoot
  t2 := Elkies28.K28Z032.datum218.translatedRoot
  exponent := Elkies28.K28Z032.datum216.exponent
  root0 := Elkies28.K28Z032.datum216.root
  root1 := Elkies28.K28Z032.datum217.root
  root2 := Elkies28.K28Z032.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨79633, by decide⟩ ⟨79634, by decide⟩ ⟨79635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146947) = [(79633, 2), (79634, 2), (79635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum216 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum217 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum218 ∈ Elkies28.K28C398.rawData := by simp [Elkies28.K28C398.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z032.datum216 (mem398 Elkies28.K28Z032.datum216 hm0) ⟨79633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum217 (mem398 Elkies28.K28Z032.datum217 hm1) ⟨79634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z032.datum218 (mem398 Elkies28.K28Z032.datum218 hm2) ⟨79635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146947

def part000 : List (Fin 149155) := [rowFin 146848, rowFin 146849, rowFin 146850, rowFin 146851, rowFin 146852, rowFin 146853, rowFin 146854, rowFin 146855, rowFin 146856, rowFin 146857]

def part001 : List (Fin 149155) := [rowFin 146858, rowFin 146859, rowFin 146860, rowFin 146861, rowFin 146862, rowFin 146863, rowFin 146864, rowFin 146865, rowFin 146866, rowFin 146867]

def part002 : List (Fin 149155) := [rowFin 146868, rowFin 146869, rowFin 146870, rowFin 146871, rowFin 146872, rowFin 146873, rowFin 146874, rowFin 146875, rowFin 146876, rowFin 146877]

def part003 : List (Fin 149155) := [rowFin 146878, rowFin 146879, rowFin 146880, rowFin 146881, rowFin 146882, rowFin 146883, rowFin 146884, rowFin 146885, rowFin 146886, rowFin 146887]

def part004 : List (Fin 149155) := [rowFin 146888, rowFin 146889, rowFin 146890, rowFin 146891, rowFin 146892, rowFin 146893, rowFin 146894, rowFin 146895, rowFin 146896, rowFin 146897]

def part005 : List (Fin 149155) := [rowFin 146898, rowFin 146899, rowFin 146900, rowFin 146901, rowFin 146902, rowFin 146903, rowFin 146904, rowFin 146905, rowFin 146906, rowFin 146907]

def part006 : List (Fin 149155) := [rowFin 146908, rowFin 146909, rowFin 146910, rowFin 146911, rowFin 146912, rowFin 146913, rowFin 146914, rowFin 146915, rowFin 146916, rowFin 146917]

def part007 : List (Fin 149155) := [rowFin 146918, rowFin 146919, rowFin 146920, rowFin 146921, rowFin 146922, rowFin 146923, rowFin 146924, rowFin 146925, rowFin 146926, rowFin 146927]

def part008 : List (Fin 149155) := [rowFin 146928, rowFin 146929, rowFin 146930, rowFin 146931, rowFin 146932, rowFin 146933, rowFin 146934, rowFin 146935, rowFin 146936, rowFin 146937]

def part009 : List (Fin 149155) := [rowFin 146938, rowFin 146939, rowFin 146940, rowFin 146941, rowFin 146942, rowFin 146943, rowFin 146944, rowFin 146945, rowFin 146946, rowFin 146947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146848.done (And.intro Row146849.done (And.intro Row146850.done (And.intro Row146851.done (And.intro Row146852.done (And.intro Row146853.done (And.intro Row146854.done (And.intro Row146855.done (And.intro Row146856.done (Row146857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146858.done (And.intro Row146859.done (And.intro Row146860.done (And.intro Row146861.done (And.intro Row146862.done (And.intro Row146863.done (And.intro Row146864.done (And.intro Row146865.done (And.intro Row146866.done (Row146867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146868.done (And.intro Row146869.done (And.intro Row146870.done (And.intro Row146871.done (And.intro Row146872.done (And.intro Row146873.done (And.intro Row146874.done (And.intro Row146875.done (And.intro Row146876.done (Row146877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146878.done (And.intro Row146879.done (And.intro Row146880.done (And.intro Row146881.done (And.intro Row146882.done (And.intro Row146883.done (And.intro Row146884.done (And.intro Row146885.done (And.intro Row146886.done (Row146887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146888.done (And.intro Row146889.done (And.intro Row146890.done (And.intro Row146891.done (And.intro Row146892.done (And.intro Row146893.done (And.intro Row146894.done (And.intro Row146895.done (And.intro Row146896.done (Row146897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146898.done (And.intro Row146899.done (And.intro Row146900.done (And.intro Row146901.done (And.intro Row146902.done (And.intro Row146903.done (And.intro Row146904.done (And.intro Row146905.done (And.intro Row146906.done (Row146907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146908.done (And.intro Row146909.done (And.intro Row146910.done (And.intro Row146911.done (And.intro Row146912.done (And.intro Row146913.done (And.intro Row146914.done (And.intro Row146915.done (And.intro Row146916.done (Row146917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146918.done (And.intro Row146919.done (And.intro Row146920.done (And.intro Row146921.done (And.intro Row146922.done (And.intro Row146923.done (And.intro Row146924.done (And.intro Row146925.done (And.intro Row146926.done (Row146927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146928.done (And.intro Row146929.done (And.intro Row146930.done (And.intro Row146931.done (And.intro Row146932.done (And.intro Row146933.done (And.intro Row146934.done (And.intro Row146935.done (And.intro Row146936.done (Row146937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146938.done (And.intro Row146939.done (And.intro Row146940.done (And.intro Row146941.done (And.intro Row146942.done (And.intro Row146943.done (And.intro Row146944.done (And.intro Row146945.done (And.intro Row146946.done (Row146947.done)))))))))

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
end Elkies28.ScalarShards.G133
