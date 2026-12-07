import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q073
import roots.K28Q074

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G079
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem233 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C233.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem234 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C234.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem235 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C235.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem236 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C236.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row141448
local instance : Fact (Nat.Prime 570077) := ⟨Elkies28.K28Q073.datum117.prime⟩
noncomputable def split : SplitData 570077 where
  t0 := Elkies28.K28Q073.datum117.translatedRoot
  t1 := Elkies28.K28Q073.datum118.translatedRoot
  t2 := Elkies28.K28Q073.datum119.translatedRoot
  exponent := Elkies28.K28Q073.datum117.exponent
  root0 := Elkies28.K28Q073.datum117.root
  root1 := Elkies28.K28Q073.datum118.root
  root2 := Elkies28.K28Q073.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46734, by decide⟩ ⟨46735, by decide⟩ ⟨46736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141448) = [(46734, 2), (46735, 2), (46736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum117 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum118 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum119 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum117 (mem233 Elkies28.K28Q073.datum117 hm0) ⟨46734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum118 (mem233 Elkies28.K28Q073.datum118 hm1) ⟨46735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum119 (mem233 Elkies28.K28Q073.datum119 hm2) ⟨46736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141448

namespace Row141449
local instance : Fact (Nat.Prime 570083) := ⟨Elkies28.K28Q073.datum120.prime⟩
noncomputable def split : SplitData 570083 where
  t0 := Elkies28.K28Q073.datum120.translatedRoot
  t1 := Elkies28.K28Q073.datum121.translatedRoot
  t2 := Elkies28.K28Q073.datum122.translatedRoot
  exponent := Elkies28.K28Q073.datum120.exponent
  root0 := Elkies28.K28Q073.datum120.root
  root1 := Elkies28.K28Q073.datum121.root
  root2 := Elkies28.K28Q073.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46737, by decide⟩ ⟨46738, by decide⟩ ⟨46739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141449) = [(46737, 2), (46738, 2), (46739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum120 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum121 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum122 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum120 (mem233 Elkies28.K28Q073.datum120 hm0) ⟨46737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum121 (mem233 Elkies28.K28Q073.datum121 hm1) ⟨46738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum122 (mem233 Elkies28.K28Q073.datum122 hm2) ⟨46739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141449

namespace Row141450
local instance : Fact (Nat.Prime 570161) := ⟨Elkies28.K28Q073.datum128.prime⟩
noncomputable def split : SplitData 570161 where
  t0 := Elkies28.K28Q073.datum128.translatedRoot
  t1 := Elkies28.K28Q073.datum129.translatedRoot
  t2 := Elkies28.K28Q073.datum130.translatedRoot
  exponent := Elkies28.K28Q073.datum128.exponent
  root0 := Elkies28.K28Q073.datum128.root
  root1 := Elkies28.K28Q073.datum129.root
  root2 := Elkies28.K28Q073.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46745, by decide⟩ ⟨46746, by decide⟩ ⟨46747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141450) = [(46745, 2), (46746, 2), (46747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum128 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum129 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum130 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum128 (mem233 Elkies28.K28Q073.datum128 hm0) ⟨46745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum129 (mem233 Elkies28.K28Q073.datum129 hm1) ⟨46746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum130 (mem233 Elkies28.K28Q073.datum130 hm2) ⟨46747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141450

namespace Row141451
local instance : Fact (Nat.Prime 570217) := ⟨Elkies28.K28Q073.datum133.prime⟩
noncomputable def split : SplitData 570217 where
  t0 := Elkies28.K28Q073.datum133.translatedRoot
  t1 := Elkies28.K28Q073.datum134.translatedRoot
  t2 := Elkies28.K28Q073.datum135.translatedRoot
  exponent := Elkies28.K28Q073.datum133.exponent
  root0 := Elkies28.K28Q073.datum133.root
  root1 := Elkies28.K28Q073.datum134.root
  root2 := Elkies28.K28Q073.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46750, by decide⟩ ⟨46751, by decide⟩ ⟨46752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141451) = [(46750, 2), (46751, 2), (46752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum133 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum134 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum135 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum133 (mem233 Elkies28.K28Q073.datum133 hm0) ⟨46750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum134 (mem233 Elkies28.K28Q073.datum134 hm1) ⟨46751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum135 (mem233 Elkies28.K28Q073.datum135 hm2) ⟨46752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141451

namespace Row141452
local instance : Fact (Nat.Prime 570233) := ⟨Elkies28.K28Q073.datum137.prime⟩
noncomputable def split : SplitData 570233 where
  t0 := Elkies28.K28Q073.datum137.translatedRoot
  t1 := Elkies28.K28Q073.datum138.translatedRoot
  t2 := Elkies28.K28Q073.datum139.translatedRoot
  exponent := Elkies28.K28Q073.datum137.exponent
  root0 := Elkies28.K28Q073.datum137.root
  root1 := Elkies28.K28Q073.datum138.root
  root2 := Elkies28.K28Q073.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46754, by decide⟩ ⟨46755, by decide⟩ ⟨46756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141452) = [(46754, 2), (46755, 2), (46756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum138 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum139 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum137 (mem233 Elkies28.K28Q073.datum137 hm0) ⟨46754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum138 (mem233 Elkies28.K28Q073.datum138 hm1) ⟨46755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum139 (mem233 Elkies28.K28Q073.datum139 hm2) ⟨46756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141452

namespace Row141453
local instance : Fact (Nat.Prime 570407) := ⟨Elkies28.K28Q073.datum145.prime⟩
noncomputable def split : SplitData 570407 where
  t0 := Elkies28.K28Q073.datum145.translatedRoot
  t1 := Elkies28.K28Q073.datum146.translatedRoot
  t2 := Elkies28.K28Q073.datum147.translatedRoot
  exponent := Elkies28.K28Q073.datum145.exponent
  root0 := Elkies28.K28Q073.datum145.root
  root1 := Elkies28.K28Q073.datum146.root
  root2 := Elkies28.K28Q073.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46762, by decide⟩ ⟨46763, by decide⟩ ⟨46764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141453) = [(46762, 2), (46763, 2), (46764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum145 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum146 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum147 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum145 (mem233 Elkies28.K28Q073.datum145 hm0) ⟨46762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum146 (mem233 Elkies28.K28Q073.datum146 hm1) ⟨46763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum147 (mem233 Elkies28.K28Q073.datum147 hm2) ⟨46764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141453

namespace Row141454
local instance : Fact (Nat.Prime 570419) := ⟨Elkies28.K28Q073.datum148.prime⟩
noncomputable def split : SplitData 570419 where
  t0 := Elkies28.K28Q073.datum148.translatedRoot
  t1 := Elkies28.K28Q073.datum149.translatedRoot
  t2 := Elkies28.K28Q073.datum150.translatedRoot
  exponent := Elkies28.K28Q073.datum148.exponent
  root0 := Elkies28.K28Q073.datum148.root
  root1 := Elkies28.K28Q073.datum149.root
  root2 := Elkies28.K28Q073.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46765, by decide⟩ ⟨46766, by decide⟩ ⟨46767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141454) = [(46765, 2), (46766, 2), (46767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum148 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum149 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum150 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum148 (mem233 Elkies28.K28Q073.datum148 hm0) ⟨46765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum149 (mem233 Elkies28.K28Q073.datum149 hm1) ⟨46766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum150 (mem233 Elkies28.K28Q073.datum150 hm2) ⟨46767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141454

namespace Row141455
local instance : Fact (Nat.Prime 570491) := ⟨Elkies28.K28Q073.datum155.prime⟩
noncomputable def split : SplitData 570491 where
  t0 := Elkies28.K28Q073.datum155.translatedRoot
  t1 := Elkies28.K28Q073.datum156.translatedRoot
  t2 := Elkies28.K28Q073.datum157.translatedRoot
  exponent := Elkies28.K28Q073.datum155.exponent
  root0 := Elkies28.K28Q073.datum155.root
  root1 := Elkies28.K28Q073.datum156.root
  root2 := Elkies28.K28Q073.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46772, by decide⟩ ⟨46773, by decide⟩ ⟨46774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141455) = [(46772, 2), (46773, 2), (46774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum155 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum156 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum157 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum155 (mem233 Elkies28.K28Q073.datum155 hm0) ⟨46772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum156 (mem233 Elkies28.K28Q073.datum156 hm1) ⟨46773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum157 (mem233 Elkies28.K28Q073.datum157 hm2) ⟨46774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141455

namespace Row141456
local instance : Fact (Nat.Prime 570509) := ⟨Elkies28.K28Q073.datum160.prime⟩
noncomputable def split : SplitData 570509 where
  t0 := Elkies28.K28Q073.datum160.translatedRoot
  t1 := Elkies28.K28Q073.datum161.translatedRoot
  t2 := Elkies28.K28Q073.datum162.translatedRoot
  exponent := Elkies28.K28Q073.datum160.exponent
  root0 := Elkies28.K28Q073.datum160.root
  root1 := Elkies28.K28Q073.datum161.root
  root2 := Elkies28.K28Q073.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46777, by decide⟩ ⟨46778, by decide⟩ ⟨46779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141456) = [(46777, 2), (46778, 2), (46779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum160 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum161 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum162 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum160 (mem233 Elkies28.K28Q073.datum160 hm0) ⟨46777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum161 (mem233 Elkies28.K28Q073.datum161 hm1) ⟨46778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum162 (mem233 Elkies28.K28Q073.datum162 hm2) ⟨46779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141456

namespace Row141457
local instance : Fact (Nat.Prime 570511) := ⟨Elkies28.K28Q073.datum163.prime⟩
noncomputable def split : SplitData 570511 where
  t0 := Elkies28.K28Q073.datum163.translatedRoot
  t1 := Elkies28.K28Q073.datum164.translatedRoot
  t2 := Elkies28.K28Q073.datum165.translatedRoot
  exponent := Elkies28.K28Q073.datum163.exponent
  root0 := Elkies28.K28Q073.datum163.root
  root1 := Elkies28.K28Q073.datum164.root
  root2 := Elkies28.K28Q073.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46780, by decide⟩ ⟨46781, by decide⟩ ⟨46782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141457) = [(46780, 2), (46781, 2), (46782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum163 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum164 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum165 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum163 (mem233 Elkies28.K28Q073.datum163 hm0) ⟨46780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum164 (mem233 Elkies28.K28Q073.datum164 hm1) ⟨46781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum165 (mem233 Elkies28.K28Q073.datum165 hm2) ⟨46782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141457

namespace Row141458
local instance : Fact (Nat.Prime 570569) := ⟨Elkies28.K28Q073.datum171.prime⟩
noncomputable def split : SplitData 570569 where
  t0 := Elkies28.K28Q073.datum171.translatedRoot
  t1 := Elkies28.K28Q073.datum172.translatedRoot
  t2 := Elkies28.K28Q073.datum173.translatedRoot
  exponent := Elkies28.K28Q073.datum171.exponent
  root0 := Elkies28.K28Q073.datum171.root
  root1 := Elkies28.K28Q073.datum172.root
  root2 := Elkies28.K28Q073.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46788, by decide⟩ ⟨46789, by decide⟩ ⟨46790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141458) = [(46788, 2), (46789, 2), (46790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum171 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum172 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum173 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum171 (mem233 Elkies28.K28Q073.datum171 hm0) ⟨46788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum172 (mem233 Elkies28.K28Q073.datum172 hm1) ⟨46789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum173 (mem233 Elkies28.K28Q073.datum173 hm2) ⟨46790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141458

namespace Row141459
local instance : Fact (Nat.Prime 570601) := ⟨Elkies28.K28Q073.datum174.prime⟩
noncomputable def split : SplitData 570601 where
  t0 := Elkies28.K28Q073.datum174.translatedRoot
  t1 := Elkies28.K28Q073.datum175.translatedRoot
  t2 := Elkies28.K28Q073.datum176.translatedRoot
  exponent := Elkies28.K28Q073.datum174.exponent
  root0 := Elkies28.K28Q073.datum174.root
  root1 := Elkies28.K28Q073.datum175.root
  root2 := Elkies28.K28Q073.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46791, by decide⟩ ⟨46792, by decide⟩ ⟨46793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141459) = [(46791, 2), (46792, 2), (46793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum174 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum175 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum176 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum174 (mem233 Elkies28.K28Q073.datum174 hm0) ⟨46791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum175 (mem233 Elkies28.K28Q073.datum175 hm1) ⟨46792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum176 (mem233 Elkies28.K28Q073.datum176 hm2) ⟨46793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141459

namespace Row141460
local instance : Fact (Nat.Prime 570643) := ⟨Elkies28.K28Q073.datum178.prime⟩
noncomputable def split : SplitData 570643 where
  t0 := Elkies28.K28Q073.datum178.translatedRoot
  t1 := Elkies28.K28Q073.datum179.translatedRoot
  t2 := Elkies28.K28Q073.datum180.translatedRoot
  exponent := Elkies28.K28Q073.datum178.exponent
  root0 := Elkies28.K28Q073.datum178.root
  root1 := Elkies28.K28Q073.datum179.root
  root2 := Elkies28.K28Q073.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46795, by decide⟩ ⟨46796, by decide⟩ ⟨46797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141460) = [(46795, 2), (46796, 2), (46797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum178 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum179 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum180 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum178 (mem233 Elkies28.K28Q073.datum178 hm0) ⟨46795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum179 (mem233 Elkies28.K28Q073.datum179 hm1) ⟨46796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum180 (mem233 Elkies28.K28Q073.datum180 hm2) ⟨46797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141460

namespace Row141461
local instance : Fact (Nat.Prime 570671) := ⟨Elkies28.K28Q073.datum182.prime⟩
noncomputable def split : SplitData 570671 where
  t0 := Elkies28.K28Q073.datum182.translatedRoot
  t1 := Elkies28.K28Q073.datum183.translatedRoot
  t2 := Elkies28.K28Q073.datum184.translatedRoot
  exponent := Elkies28.K28Q073.datum182.exponent
  root0 := Elkies28.K28Q073.datum182.root
  root1 := Elkies28.K28Q073.datum183.root
  root2 := Elkies28.K28Q073.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46799, by decide⟩ ⟨46800, by decide⟩ ⟨46801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141461) = [(46799, 2), (46800, 2), (46801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum182 ∈ Elkies28.K28C233.rawData := by simp [Elkies28.K28C233.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum183 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum184 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum182 (mem233 Elkies28.K28Q073.datum182 hm0) ⟨46799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum183 (mem234 Elkies28.K28Q073.datum183 hm1) ⟨46800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum184 (mem234 Elkies28.K28Q073.datum184 hm2) ⟨46801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141461

namespace Row141462
local instance : Fact (Nat.Prime 570737) := ⟨Elkies28.K28Q073.datum188.prime⟩
noncomputable def split : SplitData 570737 where
  t0 := Elkies28.K28Q073.datum188.translatedRoot
  t1 := Elkies28.K28Q073.datum189.translatedRoot
  t2 := Elkies28.K28Q073.datum190.translatedRoot
  exponent := Elkies28.K28Q073.datum188.exponent
  root0 := Elkies28.K28Q073.datum188.root
  root1 := Elkies28.K28Q073.datum189.root
  root2 := Elkies28.K28Q073.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46805, by decide⟩ ⟨46806, by decide⟩ ⟨46807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141462) = [(46805, 2), (46806, 2), (46807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum188 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum189 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum190 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum188 (mem234 Elkies28.K28Q073.datum188 hm0) ⟨46805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum189 (mem234 Elkies28.K28Q073.datum189 hm1) ⟨46806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum190 (mem234 Elkies28.K28Q073.datum190 hm2) ⟨46807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141462

namespace Row141463
local instance : Fact (Nat.Prime 570839) := ⟨Elkies28.K28Q073.datum193.prime⟩
noncomputable def split : SplitData 570839 where
  t0 := Elkies28.K28Q073.datum193.translatedRoot
  t1 := Elkies28.K28Q073.datum194.translatedRoot
  t2 := Elkies28.K28Q073.datum195.translatedRoot
  exponent := Elkies28.K28Q073.datum193.exponent
  root0 := Elkies28.K28Q073.datum193.root
  root1 := Elkies28.K28Q073.datum194.root
  root2 := Elkies28.K28Q073.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46810, by decide⟩ ⟨46811, by decide⟩ ⟨46812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141463) = [(46810, 2), (46811, 2), (46812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum193 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum194 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum195 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum193 (mem234 Elkies28.K28Q073.datum193 hm0) ⟨46810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum194 (mem234 Elkies28.K28Q073.datum194 hm1) ⟨46811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum195 (mem234 Elkies28.K28Q073.datum195 hm2) ⟨46812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141463

namespace Row141464
local instance : Fact (Nat.Prime 570841) := ⟨Elkies28.K28Q073.datum196.prime⟩
noncomputable def split : SplitData 570841 where
  t0 := Elkies28.K28Q073.datum196.translatedRoot
  t1 := Elkies28.K28Q073.datum197.translatedRoot
  t2 := Elkies28.K28Q073.datum198.translatedRoot
  exponent := Elkies28.K28Q073.datum196.exponent
  root0 := Elkies28.K28Q073.datum196.root
  root1 := Elkies28.K28Q073.datum197.root
  root2 := Elkies28.K28Q073.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46813, by decide⟩ ⟨46814, by decide⟩ ⟨46815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141464) = [(46813, 2), (46814, 2), (46815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum196 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum197 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum198 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum196 (mem234 Elkies28.K28Q073.datum196 hm0) ⟨46813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum197 (mem234 Elkies28.K28Q073.datum197 hm1) ⟨46814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum198 (mem234 Elkies28.K28Q073.datum198 hm2) ⟨46815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141464

namespace Row141465
local instance : Fact (Nat.Prime 570887) := ⟨Elkies28.K28Q073.datum201.prime⟩
noncomputable def split : SplitData 570887 where
  t0 := Elkies28.K28Q073.datum201.translatedRoot
  t1 := Elkies28.K28Q073.datum202.translatedRoot
  t2 := Elkies28.K28Q073.datum203.translatedRoot
  exponent := Elkies28.K28Q073.datum201.exponent
  root0 := Elkies28.K28Q073.datum201.root
  root1 := Elkies28.K28Q073.datum202.root
  root2 := Elkies28.K28Q073.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46818, by decide⟩ ⟨46819, by decide⟩ ⟨46820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141465) = [(46818, 2), (46819, 2), (46820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum201 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum202 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum203 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum201 (mem234 Elkies28.K28Q073.datum201 hm0) ⟨46818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum202 (mem234 Elkies28.K28Q073.datum202 hm1) ⟨46819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum203 (mem234 Elkies28.K28Q073.datum203 hm2) ⟨46820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141465

namespace Row141466
local instance : Fact (Nat.Prime 570949) := ⟨Elkies28.K28Q073.datum204.prime⟩
noncomputable def split : SplitData 570949 where
  t0 := Elkies28.K28Q073.datum204.translatedRoot
  t1 := Elkies28.K28Q073.datum205.translatedRoot
  t2 := Elkies28.K28Q073.datum206.translatedRoot
  exponent := Elkies28.K28Q073.datum204.exponent
  root0 := Elkies28.K28Q073.datum204.root
  root1 := Elkies28.K28Q073.datum205.root
  root2 := Elkies28.K28Q073.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46821, by decide⟩ ⟨46822, by decide⟩ ⟨46823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141466) = [(46821, 2), (46822, 2), (46823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum204 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum205 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum206 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum204 (mem234 Elkies28.K28Q073.datum204 hm0) ⟨46821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum205 (mem234 Elkies28.K28Q073.datum205 hm1) ⟨46822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum206 (mem234 Elkies28.K28Q073.datum206 hm2) ⟨46823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141466

namespace Row141467
local instance : Fact (Nat.Prime 570991) := ⟨Elkies28.K28Q073.datum209.prime⟩
noncomputable def split : SplitData 570991 where
  t0 := Elkies28.K28Q073.datum209.translatedRoot
  t1 := Elkies28.K28Q073.datum210.translatedRoot
  t2 := Elkies28.K28Q073.datum211.translatedRoot
  exponent := Elkies28.K28Q073.datum209.exponent
  root0 := Elkies28.K28Q073.datum209.root
  root1 := Elkies28.K28Q073.datum210.root
  root2 := Elkies28.K28Q073.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46826, by decide⟩ ⟨46827, by decide⟩ ⟨46828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141467) = [(46826, 2), (46827, 2), (46828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum209 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum210 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum211 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum209 (mem234 Elkies28.K28Q073.datum209 hm0) ⟨46826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum210 (mem234 Elkies28.K28Q073.datum210 hm1) ⟨46827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum211 (mem234 Elkies28.K28Q073.datum211 hm2) ⟨46828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141467

namespace Row141468
local instance : Fact (Nat.Prime 571037) := ⟨Elkies28.K28Q073.datum213.prime⟩
noncomputable def split : SplitData 571037 where
  t0 := Elkies28.K28Q073.datum213.translatedRoot
  t1 := Elkies28.K28Q073.datum214.translatedRoot
  t2 := Elkies28.K28Q073.datum215.translatedRoot
  exponent := Elkies28.K28Q073.datum213.exponent
  root0 := Elkies28.K28Q073.datum213.root
  root1 := Elkies28.K28Q073.datum214.root
  root2 := Elkies28.K28Q073.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46830, by decide⟩ ⟨46831, by decide⟩ ⟨46832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141468) = [(46830, 2), (46831, 2), (46832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum213 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum214 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum215 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum213 (mem234 Elkies28.K28Q073.datum213 hm0) ⟨46830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum214 (mem234 Elkies28.K28Q073.datum214 hm1) ⟨46831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum215 (mem234 Elkies28.K28Q073.datum215 hm2) ⟨46832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141468

namespace Row141469
local instance : Fact (Nat.Prime 571093) := ⟨Elkies28.K28Q073.datum217.prime⟩
noncomputable def split : SplitData 571093 where
  t0 := Elkies28.K28Q073.datum217.translatedRoot
  t1 := Elkies28.K28Q073.datum218.translatedRoot
  t2 := Elkies28.K28Q073.datum219.translatedRoot
  exponent := Elkies28.K28Q073.datum217.exponent
  root0 := Elkies28.K28Q073.datum217.root
  root1 := Elkies28.K28Q073.datum218.root
  root2 := Elkies28.K28Q073.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46834, by decide⟩ ⟨46835, by decide⟩ ⟨46836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141469) = [(46834, 2), (46835, 2), (46836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum217 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum218 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum219 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum217 (mem234 Elkies28.K28Q073.datum217 hm0) ⟨46834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum218 (mem234 Elkies28.K28Q073.datum218 hm1) ⟨46835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum219 (mem234 Elkies28.K28Q073.datum219 hm2) ⟨46836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141469

namespace Row141470
local instance : Fact (Nat.Prime 571133) := ⟨Elkies28.K28Q073.datum221.prime⟩
noncomputable def split : SplitData 571133 where
  t0 := Elkies28.K28Q073.datum221.translatedRoot
  t1 := Elkies28.K28Q073.datum222.translatedRoot
  t2 := Elkies28.K28Q073.datum223.translatedRoot
  exponent := Elkies28.K28Q073.datum221.exponent
  root0 := Elkies28.K28Q073.datum221.root
  root1 := Elkies28.K28Q073.datum222.root
  root2 := Elkies28.K28Q073.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46838, by decide⟩ ⟨46839, by decide⟩ ⟨46840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141470) = [(46838, 2), (46839, 2), (46840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum221 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum222 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum223 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum221 (mem234 Elkies28.K28Q073.datum221 hm0) ⟨46838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum222 (mem234 Elkies28.K28Q073.datum222 hm1) ⟨46839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum223 (mem234 Elkies28.K28Q073.datum223 hm2) ⟨46840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141470

namespace Row141471
local instance : Fact (Nat.Prime 571147) := ⟨Elkies28.K28Q073.datum224.prime⟩
noncomputable def split : SplitData 571147 where
  t0 := Elkies28.K28Q073.datum224.translatedRoot
  t1 := Elkies28.K28Q073.datum225.translatedRoot
  t2 := Elkies28.K28Q073.datum226.translatedRoot
  exponent := Elkies28.K28Q073.datum224.exponent
  root0 := Elkies28.K28Q073.datum224.root
  root1 := Elkies28.K28Q073.datum225.root
  root2 := Elkies28.K28Q073.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46841, by decide⟩ ⟨46842, by decide⟩ ⟨46843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141471) = [(46841, 2), (46842, 2), (46843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum224 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum225 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum226 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum224 (mem234 Elkies28.K28Q073.datum224 hm0) ⟨46841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum225 (mem234 Elkies28.K28Q073.datum225 hm1) ⟨46842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum226 (mem234 Elkies28.K28Q073.datum226 hm2) ⟨46843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141471

namespace Row141472
local instance : Fact (Nat.Prime 571199) := ⟨Elkies28.K28Q073.datum228.prime⟩
noncomputable def split : SplitData 571199 where
  t0 := Elkies28.K28Q073.datum228.translatedRoot
  t1 := Elkies28.K28Q073.datum229.translatedRoot
  t2 := Elkies28.K28Q073.datum230.translatedRoot
  exponent := Elkies28.K28Q073.datum228.exponent
  root0 := Elkies28.K28Q073.datum228.root
  root1 := Elkies28.K28Q073.datum229.root
  root2 := Elkies28.K28Q073.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46845, by decide⟩ ⟨46846, by decide⟩ ⟨46847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141472) = [(46845, 2), (46846, 2), (46847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum228 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum229 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum230 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum228 (mem234 Elkies28.K28Q073.datum228 hm0) ⟨46845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum229 (mem234 Elkies28.K28Q073.datum229 hm1) ⟨46846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum230 (mem234 Elkies28.K28Q073.datum230 hm2) ⟨46847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141472

namespace Row141473
local instance : Fact (Nat.Prime 571201) := ⟨Elkies28.K28Q073.datum231.prime⟩
noncomputable def split : SplitData 571201 where
  t0 := Elkies28.K28Q073.datum231.translatedRoot
  t1 := Elkies28.K28Q073.datum232.translatedRoot
  t2 := Elkies28.K28Q073.datum233.translatedRoot
  exponent := Elkies28.K28Q073.datum231.exponent
  root0 := Elkies28.K28Q073.datum231.root
  root1 := Elkies28.K28Q073.datum232.root
  root2 := Elkies28.K28Q073.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46848, by decide⟩ ⟨46849, by decide⟩ ⟨46850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141473) = [(46848, 2), (46849, 2), (46850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum231 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum232 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum233 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum231 (mem234 Elkies28.K28Q073.datum231 hm0) ⟨46848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum232 (mem234 Elkies28.K28Q073.datum232 hm1) ⟨46849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum233 (mem234 Elkies28.K28Q073.datum233 hm2) ⟨46850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141473

namespace Row141474
local instance : Fact (Nat.Prime 571261) := ⟨Elkies28.K28Q073.datum238.prime⟩
noncomputable def split : SplitData 571261 where
  t0 := Elkies28.K28Q073.datum238.translatedRoot
  t1 := Elkies28.K28Q073.datum239.translatedRoot
  t2 := Elkies28.K28Q073.datum240.translatedRoot
  exponent := Elkies28.K28Q073.datum238.exponent
  root0 := Elkies28.K28Q073.datum238.root
  root1 := Elkies28.K28Q073.datum239.root
  root2 := Elkies28.K28Q073.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46855, by decide⟩ ⟨46856, by decide⟩ ⟨46857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141474) = [(46855, 2), (46856, 2), (46857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum238 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum239 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum240 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum238 (mem234 Elkies28.K28Q073.datum238 hm0) ⟨46855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum239 (mem234 Elkies28.K28Q073.datum239 hm1) ⟨46856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum240 (mem234 Elkies28.K28Q073.datum240 hm2) ⟨46857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141474

namespace Row141475
local instance : Fact (Nat.Prime 571279) := ⟨Elkies28.K28Q073.datum241.prime⟩
noncomputable def split : SplitData 571279 where
  t0 := Elkies28.K28Q073.datum241.translatedRoot
  t1 := Elkies28.K28Q073.datum242.translatedRoot
  t2 := Elkies28.K28Q073.datum243.translatedRoot
  exponent := Elkies28.K28Q073.datum241.exponent
  root0 := Elkies28.K28Q073.datum241.root
  root1 := Elkies28.K28Q073.datum242.root
  root2 := Elkies28.K28Q073.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46858, by decide⟩ ⟨46859, by decide⟩ ⟨46860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141475) = [(46858, 2), (46859, 2), (46860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum241 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum242 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum243 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum241 (mem234 Elkies28.K28Q073.datum241 hm0) ⟨46858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum242 (mem234 Elkies28.K28Q073.datum242 hm1) ⟨46859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum243 (mem234 Elkies28.K28Q073.datum243 hm2) ⟨46860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141475

namespace Row141476
local instance : Fact (Nat.Prime 571321) := ⟨Elkies28.K28Q073.datum245.prime⟩
noncomputable def split : SplitData 571321 where
  t0 := Elkies28.K28Q073.datum245.translatedRoot
  t1 := Elkies28.K28Q073.datum246.translatedRoot
  t2 := Elkies28.K28Q073.datum247.translatedRoot
  exponent := Elkies28.K28Q073.datum245.exponent
  root0 := Elkies28.K28Q073.datum245.root
  root1 := Elkies28.K28Q073.datum246.root
  root2 := Elkies28.K28Q073.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46862, by decide⟩ ⟨46863, by decide⟩ ⟨46864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141476) = [(46862, 2), (46863, 2), (46864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum245 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum246 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum247 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum245 (mem234 Elkies28.K28Q073.datum245 hm0) ⟨46862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum246 (mem234 Elkies28.K28Q073.datum246 hm1) ⟨46863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum247 (mem234 Elkies28.K28Q073.datum247 hm2) ⟨46864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141476

namespace Row141477
local instance : Fact (Nat.Prime 571331) := ⟨Elkies28.K28Q073.datum248.prime⟩
noncomputable def split : SplitData 571331 where
  t0 := Elkies28.K28Q073.datum248.translatedRoot
  t1 := Elkies28.K28Q073.datum249.translatedRoot
  t2 := Elkies28.K28Q073.datum250.translatedRoot
  exponent := Elkies28.K28Q073.datum248.exponent
  root0 := Elkies28.K28Q073.datum248.root
  root1 := Elkies28.K28Q073.datum249.root
  root2 := Elkies28.K28Q073.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46865, by decide⟩ ⟨46866, by decide⟩ ⟨46867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141477) = [(46865, 2), (46866, 2), (46867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum248 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum249 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum250 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum248 (mem234 Elkies28.K28Q073.datum248 hm0) ⟨46865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum249 (mem234 Elkies28.K28Q073.datum249 hm1) ⟨46866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum250 (mem234 Elkies28.K28Q073.datum250 hm2) ⟨46867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141477

namespace Row141478
local instance : Fact (Nat.Prime 571399) := ⟨Elkies28.K28Q073.datum254.prime⟩
noncomputable def split : SplitData 571399 where
  t0 := Elkies28.K28Q073.datum254.translatedRoot
  t1 := Elkies28.K28Q073.datum255.translatedRoot
  t2 := Elkies28.K28Q073.datum256.translatedRoot
  exponent := Elkies28.K28Q073.datum254.exponent
  root0 := Elkies28.K28Q073.datum254.root
  root1 := Elkies28.K28Q073.datum255.root
  root2 := Elkies28.K28Q073.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46871, by decide⟩ ⟨46872, by decide⟩ ⟨46873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141478) = [(46871, 2), (46872, 2), (46873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum254 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum255 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum256 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum254 (mem234 Elkies28.K28Q073.datum254 hm0) ⟨46871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum255 (mem234 Elkies28.K28Q073.datum255 hm1) ⟨46872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum256 (mem234 Elkies28.K28Q073.datum256 hm2) ⟨46873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141478

namespace Row141479
local instance : Fact (Nat.Prime 571741) := ⟨Elkies28.K28Q073.datum270.prime⟩
noncomputable def split : SplitData 571741 where
  t0 := Elkies28.K28Q073.datum270.translatedRoot
  t1 := Elkies28.K28Q073.datum271.translatedRoot
  t2 := Elkies28.K28Q073.datum272.translatedRoot
  exponent := Elkies28.K28Q073.datum270.exponent
  root0 := Elkies28.K28Q073.datum270.root
  root1 := Elkies28.K28Q073.datum271.root
  root2 := Elkies28.K28Q073.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46887, by decide⟩ ⟨46888, by decide⟩ ⟨46889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141479) = [(46887, 2), (46888, 2), (46889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum270 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum271 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum272 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum270 (mem234 Elkies28.K28Q073.datum270 hm0) ⟨46887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum271 (mem234 Elkies28.K28Q073.datum271 hm1) ⟨46888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum272 (mem234 Elkies28.K28Q073.datum272 hm2) ⟨46889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141479

namespace Row141480
local instance : Fact (Nat.Prime 571783) := ⟨Elkies28.K28Q073.datum273.prime⟩
noncomputable def split : SplitData 571783 where
  t0 := Elkies28.K28Q073.datum273.translatedRoot
  t1 := Elkies28.K28Q073.datum274.translatedRoot
  t2 := Elkies28.K28Q073.datum275.translatedRoot
  exponent := Elkies28.K28Q073.datum273.exponent
  root0 := Elkies28.K28Q073.datum273.root
  root1 := Elkies28.K28Q073.datum274.root
  root2 := Elkies28.K28Q073.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46890, by decide⟩ ⟨46891, by decide⟩ ⟨46892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141480) = [(46890, 2), (46891, 2), (46892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum273 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum274 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum275 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum273 (mem234 Elkies28.K28Q073.datum273 hm0) ⟨46890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum274 (mem234 Elkies28.K28Q073.datum274 hm1) ⟨46891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum275 (mem234 Elkies28.K28Q073.datum275 hm2) ⟨46892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141480

namespace Row141481
local instance : Fact (Nat.Prime 571871) := ⟨Elkies28.K28Q073.datum283.prime⟩
noncomputable def split : SplitData 571871 where
  t0 := Elkies28.K28Q073.datum283.translatedRoot
  t1 := Elkies28.K28Q073.datum284.translatedRoot
  t2 := Elkies28.K28Q073.datum285.translatedRoot
  exponent := Elkies28.K28Q073.datum283.exponent
  root0 := Elkies28.K28Q073.datum283.root
  root1 := Elkies28.K28Q073.datum284.root
  root2 := Elkies28.K28Q073.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46900, by decide⟩ ⟨46901, by decide⟩ ⟨46902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141481) = [(46900, 2), (46901, 2), (46902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum283 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum284 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum285 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum283 (mem234 Elkies28.K28Q073.datum283 hm0) ⟨46900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum284 (mem234 Elkies28.K28Q073.datum284 hm1) ⟨46901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum285 (mem234 Elkies28.K28Q073.datum285 hm2) ⟨46902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141481

namespace Row141482
local instance : Fact (Nat.Prime 571873) := ⟨Elkies28.K28Q073.datum286.prime⟩
noncomputable def split : SplitData 571873 where
  t0 := Elkies28.K28Q073.datum286.translatedRoot
  t1 := Elkies28.K28Q073.datum287.translatedRoot
  t2 := Elkies28.K28Q073.datum288.translatedRoot
  exponent := Elkies28.K28Q073.datum286.exponent
  root0 := Elkies28.K28Q073.datum286.root
  root1 := Elkies28.K28Q073.datum287.root
  root2 := Elkies28.K28Q073.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46903, by decide⟩ ⟨46904, by decide⟩ ⟨46905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141482) = [(46903, 2), (46904, 2), (46905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum286 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum287 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum288 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum286 (mem234 Elkies28.K28Q073.datum286 hm0) ⟨46903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum287 (mem234 Elkies28.K28Q073.datum287 hm1) ⟨46904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum288 (mem234 Elkies28.K28Q073.datum288 hm2) ⟨46905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141482

namespace Row141483
local instance : Fact (Nat.Prime 571933) := ⟨Elkies28.K28Q073.datum291.prime⟩
noncomputable def split : SplitData 571933 where
  t0 := Elkies28.K28Q073.datum291.translatedRoot
  t1 := Elkies28.K28Q073.datum292.translatedRoot
  t2 := Elkies28.K28Q073.datum293.translatedRoot
  exponent := Elkies28.K28Q073.datum291.exponent
  root0 := Elkies28.K28Q073.datum291.root
  root1 := Elkies28.K28Q073.datum292.root
  root2 := Elkies28.K28Q073.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46908, by decide⟩ ⟨46909, by decide⟩ ⟨46910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141483) = [(46908, 2), (46909, 2), (46910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum291 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum292 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum293 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum291 (mem234 Elkies28.K28Q073.datum291 hm0) ⟨46908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum292 (mem234 Elkies28.K28Q073.datum292 hm1) ⟨46909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum293 (mem234 Elkies28.K28Q073.datum293 hm2) ⟨46910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141483

namespace Row141484
local instance : Fact (Nat.Prime 571973) := ⟨Elkies28.K28Q073.datum295.prime⟩
noncomputable def split : SplitData 571973 where
  t0 := Elkies28.K28Q073.datum295.translatedRoot
  t1 := Elkies28.K28Q073.datum296.translatedRoot
  t2 := Elkies28.K28Q073.datum297.translatedRoot
  exponent := Elkies28.K28Q073.datum295.exponent
  root0 := Elkies28.K28Q073.datum295.root
  root1 := Elkies28.K28Q073.datum296.root
  root2 := Elkies28.K28Q073.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46912, by decide⟩ ⟨46913, by decide⟩ ⟨46914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141484) = [(46912, 2), (46913, 2), (46914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum295 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum296 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum297 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum295 (mem234 Elkies28.K28Q073.datum295 hm0) ⟨46912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum296 (mem234 Elkies28.K28Q073.datum296 hm1) ⟨46913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum297 (mem234 Elkies28.K28Q073.datum297 hm2) ⟨46914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141484

namespace Row141485
local instance : Fact (Nat.Prime 572063) := ⟨Elkies28.K28Q073.datum303.prime⟩
noncomputable def split : SplitData 572063 where
  t0 := Elkies28.K28Q073.datum303.translatedRoot
  t1 := Elkies28.K28Q073.datum304.translatedRoot
  t2 := Elkies28.K28Q073.datum305.translatedRoot
  exponent := Elkies28.K28Q073.datum303.exponent
  root0 := Elkies28.K28Q073.datum303.root
  root1 := Elkies28.K28Q073.datum304.root
  root2 := Elkies28.K28Q073.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46920, by decide⟩ ⟨46921, by decide⟩ ⟨46922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141485) = [(46920, 2), (46921, 2), (46922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum303 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum304 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum305 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum303 (mem234 Elkies28.K28Q073.datum303 hm0) ⟨46920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum304 (mem234 Elkies28.K28Q073.datum304 hm1) ⟨46921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum305 (mem234 Elkies28.K28Q073.datum305 hm2) ⟨46922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141485

namespace Row141486
local instance : Fact (Nat.Prime 572107) := ⟨Elkies28.K28Q073.datum308.prime⟩
noncomputable def split : SplitData 572107 where
  t0 := Elkies28.K28Q073.datum308.translatedRoot
  t1 := Elkies28.K28Q073.datum309.translatedRoot
  t2 := Elkies28.K28Q073.datum310.translatedRoot
  exponent := Elkies28.K28Q073.datum308.exponent
  root0 := Elkies28.K28Q073.datum308.root
  root1 := Elkies28.K28Q073.datum309.root
  root2 := Elkies28.K28Q073.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46925, by decide⟩ ⟨46926, by decide⟩ ⟨46927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141486) = [(46925, 2), (46926, 2), (46927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum308 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum309 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum310 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum308 (mem234 Elkies28.K28Q073.datum308 hm0) ⟨46925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum309 (mem234 Elkies28.K28Q073.datum309 hm1) ⟨46926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum310 (mem234 Elkies28.K28Q073.datum310 hm2) ⟨46927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141486

namespace Row141487
local instance : Fact (Nat.Prime 572207) := ⟨Elkies28.K28Q073.datum313.prime⟩
noncomputable def split : SplitData 572207 where
  t0 := Elkies28.K28Q073.datum313.translatedRoot
  t1 := Elkies28.K28Q073.datum314.translatedRoot
  t2 := Elkies28.K28Q073.datum315.translatedRoot
  exponent := Elkies28.K28Q073.datum313.exponent
  root0 := Elkies28.K28Q073.datum313.root
  root1 := Elkies28.K28Q073.datum314.root
  root2 := Elkies28.K28Q073.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46930, by decide⟩ ⟨46931, by decide⟩ ⟨46932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141487) = [(46930, 2), (46931, 2), (46932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum313 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum314 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum315 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum313 (mem234 Elkies28.K28Q073.datum313 hm0) ⟨46930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum314 (mem234 Elkies28.K28Q073.datum314 hm1) ⟨46931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum315 (mem234 Elkies28.K28Q073.datum315 hm2) ⟨46932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141487

namespace Row141488
local instance : Fact (Nat.Prime 572399) := ⟨Elkies28.K28Q073.datum324.prime⟩
noncomputable def split : SplitData 572399 where
  t0 := Elkies28.K28Q073.datum324.translatedRoot
  t1 := Elkies28.K28Q073.datum325.translatedRoot
  t2 := Elkies28.K28Q073.datum326.translatedRoot
  exponent := Elkies28.K28Q073.datum324.exponent
  root0 := Elkies28.K28Q073.datum324.root
  root1 := Elkies28.K28Q073.datum325.root
  root2 := Elkies28.K28Q073.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46941, by decide⟩ ⟨46942, by decide⟩ ⟨46943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141488) = [(46941, 2), (46942, 2), (46943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum324 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum325 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum326 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum324 (mem234 Elkies28.K28Q073.datum324 hm0) ⟨46941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum325 (mem234 Elkies28.K28Q073.datum325 hm1) ⟨46942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum326 (mem234 Elkies28.K28Q073.datum326 hm2) ⟨46943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141488

namespace Row141489
local instance : Fact (Nat.Prime 572437) := ⟨Elkies28.K28Q073.datum330.prime⟩
noncomputable def split : SplitData 572437 where
  t0 := Elkies28.K28Q073.datum330.translatedRoot
  t1 := Elkies28.K28Q073.datum331.translatedRoot
  t2 := Elkies28.K28Q073.datum332.translatedRoot
  exponent := Elkies28.K28Q073.datum330.exponent
  root0 := Elkies28.K28Q073.datum330.root
  root1 := Elkies28.K28Q073.datum331.root
  root2 := Elkies28.K28Q073.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46947, by decide⟩ ⟨46948, by decide⟩ ⟨46949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141489) = [(46947, 2), (46948, 2), (46949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum330 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum331 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum332 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum330 (mem234 Elkies28.K28Q073.datum330 hm0) ⟨46947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum331 (mem234 Elkies28.K28Q073.datum331 hm1) ⟨46948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum332 (mem234 Elkies28.K28Q073.datum332 hm2) ⟨46949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141489

namespace Row141490
local instance : Fact (Nat.Prime 572497) := ⟨Elkies28.K28Q073.datum333.prime⟩
noncomputable def split : SplitData 572497 where
  t0 := Elkies28.K28Q073.datum333.translatedRoot
  t1 := Elkies28.K28Q073.datum334.translatedRoot
  t2 := Elkies28.K28Q073.datum335.translatedRoot
  exponent := Elkies28.K28Q073.datum333.exponent
  root0 := Elkies28.K28Q073.datum333.root
  root1 := Elkies28.K28Q073.datum334.root
  root2 := Elkies28.K28Q073.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46950, by decide⟩ ⟨46951, by decide⟩ ⟨46952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141490) = [(46950, 2), (46951, 2), (46952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum333 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum334 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum335 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum333 (mem234 Elkies28.K28Q073.datum333 hm0) ⟨46950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum334 (mem234 Elkies28.K28Q073.datum334 hm1) ⟨46951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum335 (mem234 Elkies28.K28Q073.datum335 hm2) ⟨46952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141490

namespace Row141491
local instance : Fact (Nat.Prime 572587) := ⟨Elkies28.K28Q073.datum340.prime⟩
noncomputable def split : SplitData 572587 where
  t0 := Elkies28.K28Q073.datum340.translatedRoot
  t1 := Elkies28.K28Q073.datum341.translatedRoot
  t2 := Elkies28.K28Q073.datum342.translatedRoot
  exponent := Elkies28.K28Q073.datum340.exponent
  root0 := Elkies28.K28Q073.datum340.root
  root1 := Elkies28.K28Q073.datum341.root
  root2 := Elkies28.K28Q073.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46957, by decide⟩ ⟨46958, by decide⟩ ⟨46959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141491) = [(46957, 2), (46958, 2), (46959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum340 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum341 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum342 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum340 (mem234 Elkies28.K28Q073.datum340 hm0) ⟨46957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum341 (mem234 Elkies28.K28Q073.datum341 hm1) ⟨46958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum342 (mem234 Elkies28.K28Q073.datum342 hm2) ⟨46959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141491

namespace Row141492
local instance : Fact (Nat.Prime 572597) := ⟨Elkies28.K28Q073.datum343.prime⟩
noncomputable def split : SplitData 572597 where
  t0 := Elkies28.K28Q073.datum343.translatedRoot
  t1 := Elkies28.K28Q073.datum344.translatedRoot
  t2 := Elkies28.K28Q073.datum345.translatedRoot
  exponent := Elkies28.K28Q073.datum343.exponent
  root0 := Elkies28.K28Q073.datum343.root
  root1 := Elkies28.K28Q073.datum344.root
  root2 := Elkies28.K28Q073.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46960, by decide⟩ ⟨46961, by decide⟩ ⟨46962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141492) = [(46960, 2), (46961, 2), (46962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum343 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum344 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum345 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum343 (mem234 Elkies28.K28Q073.datum343 hm0) ⟨46960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum344 (mem234 Elkies28.K28Q073.datum344 hm1) ⟨46961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum345 (mem234 Elkies28.K28Q073.datum345 hm2) ⟨46962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141492

namespace Row141493
local instance : Fact (Nat.Prime 572609) := ⟨Elkies28.K28Q073.datum347.prime⟩
noncomputable def split : SplitData 572609 where
  t0 := Elkies28.K28Q073.datum347.translatedRoot
  t1 := Elkies28.K28Q073.datum348.translatedRoot
  t2 := Elkies28.K28Q073.datum349.translatedRoot
  exponent := Elkies28.K28Q073.datum347.exponent
  root0 := Elkies28.K28Q073.datum347.root
  root1 := Elkies28.K28Q073.datum348.root
  root2 := Elkies28.K28Q073.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46964, by decide⟩ ⟨46965, by decide⟩ ⟨46966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141493) = [(46964, 2), (46965, 2), (46966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum347 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum348 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum349 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum347 (mem234 Elkies28.K28Q073.datum347 hm0) ⟨46964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum348 (mem234 Elkies28.K28Q073.datum348 hm1) ⟨46965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum349 (mem234 Elkies28.K28Q073.datum349 hm2) ⟨46966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141493

namespace Row141494
local instance : Fact (Nat.Prime 572653) := ⟨Elkies28.K28Q073.datum353.prime⟩
noncomputable def split : SplitData 572653 where
  t0 := Elkies28.K28Q073.datum353.translatedRoot
  t1 := Elkies28.K28Q073.datum354.translatedRoot
  t2 := Elkies28.K28Q073.datum355.translatedRoot
  exponent := Elkies28.K28Q073.datum353.exponent
  root0 := Elkies28.K28Q073.datum353.root
  root1 := Elkies28.K28Q073.datum354.root
  root2 := Elkies28.K28Q073.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46970, by decide⟩ ⟨46971, by decide⟩ ⟨46972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141494) = [(46970, 2), (46971, 2), (46972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum353 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum354 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum355 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum353 (mem234 Elkies28.K28Q073.datum353 hm0) ⟨46970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum354 (mem234 Elkies28.K28Q073.datum354 hm1) ⟨46971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum355 (mem234 Elkies28.K28Q073.datum355 hm2) ⟨46972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141494

namespace Row141495
local instance : Fact (Nat.Prime 572657) := ⟨Elkies28.K28Q073.datum356.prime⟩
noncomputable def split : SplitData 572657 where
  t0 := Elkies28.K28Q073.datum356.translatedRoot
  t1 := Elkies28.K28Q073.datum357.translatedRoot
  t2 := Elkies28.K28Q073.datum358.translatedRoot
  exponent := Elkies28.K28Q073.datum356.exponent
  root0 := Elkies28.K28Q073.datum356.root
  root1 := Elkies28.K28Q073.datum357.root
  root2 := Elkies28.K28Q073.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46973, by decide⟩ ⟨46974, by decide⟩ ⟨46975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141495) = [(46973, 2), (46974, 2), (46975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum356 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum357 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum358 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum356 (mem234 Elkies28.K28Q073.datum356 hm0) ⟨46973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum357 (mem234 Elkies28.K28Q073.datum357 hm1) ⟨46974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum358 (mem234 Elkies28.K28Q073.datum358 hm2) ⟨46975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141495

namespace Row141496
local instance : Fact (Nat.Prime 572683) := ⟨Elkies28.K28Q073.datum360.prime⟩
noncomputable def split : SplitData 572683 where
  t0 := Elkies28.K28Q073.datum360.translatedRoot
  t1 := Elkies28.K28Q073.datum361.translatedRoot
  t2 := Elkies28.K28Q073.datum362.translatedRoot
  exponent := Elkies28.K28Q073.datum360.exponent
  root0 := Elkies28.K28Q073.datum360.root
  root1 := Elkies28.K28Q073.datum361.root
  root2 := Elkies28.K28Q073.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46977, by decide⟩ ⟨46978, by decide⟩ ⟨46979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141496) = [(46977, 2), (46978, 2), (46979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum360 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum361 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum362 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum360 (mem234 Elkies28.K28Q073.datum360 hm0) ⟨46977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum361 (mem234 Elkies28.K28Q073.datum361 hm1) ⟨46978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum362 (mem234 Elkies28.K28Q073.datum362 hm2) ⟨46979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141496

namespace Row141497
local instance : Fact (Nat.Prime 572699) := ⟨Elkies28.K28Q073.datum363.prime⟩
noncomputable def split : SplitData 572699 where
  t0 := Elkies28.K28Q073.datum363.translatedRoot
  t1 := Elkies28.K28Q073.datum364.translatedRoot
  t2 := Elkies28.K28Q073.datum365.translatedRoot
  exponent := Elkies28.K28Q073.datum363.exponent
  root0 := Elkies28.K28Q073.datum363.root
  root1 := Elkies28.K28Q073.datum364.root
  root2 := Elkies28.K28Q073.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46980, by decide⟩ ⟨46981, by decide⟩ ⟨46982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141497) = [(46980, 2), (46981, 2), (46982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum363 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum364 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum365 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum363 (mem234 Elkies28.K28Q073.datum363 hm0) ⟨46980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum364 (mem234 Elkies28.K28Q073.datum364 hm1) ⟨46981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum365 (mem234 Elkies28.K28Q073.datum365 hm2) ⟨46982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141497

namespace Row141498
local instance : Fact (Nat.Prime 572807) := ⟨Elkies28.K28Q073.datum369.prime⟩
noncomputable def split : SplitData 572807 where
  t0 := Elkies28.K28Q073.datum369.translatedRoot
  t1 := Elkies28.K28Q073.datum370.translatedRoot
  t2 := Elkies28.K28Q073.datum371.translatedRoot
  exponent := Elkies28.K28Q073.datum369.exponent
  root0 := Elkies28.K28Q073.datum369.root
  root1 := Elkies28.K28Q073.datum370.root
  root2 := Elkies28.K28Q073.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46986, by decide⟩ ⟨46987, by decide⟩ ⟨46988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141498) = [(46986, 2), (46987, 2), (46988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum369 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum370 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum371 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum369 (mem234 Elkies28.K28Q073.datum369 hm0) ⟨46986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum370 (mem234 Elkies28.K28Q073.datum370 hm1) ⟨46987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum371 (mem234 Elkies28.K28Q073.datum371 hm2) ⟨46988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141498

namespace Row141499
local instance : Fact (Nat.Prime 572813) := ⟨Elkies28.K28Q073.datum372.prime⟩
noncomputable def split : SplitData 572813 where
  t0 := Elkies28.K28Q073.datum372.translatedRoot
  t1 := Elkies28.K28Q073.datum373.translatedRoot
  t2 := Elkies28.K28Q073.datum374.translatedRoot
  exponent := Elkies28.K28Q073.datum372.exponent
  root0 := Elkies28.K28Q073.datum372.root
  root1 := Elkies28.K28Q073.datum373.root
  root2 := Elkies28.K28Q073.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46989, by decide⟩ ⟨46990, by decide⟩ ⟨46991, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141499) = [(46989, 2), (46990, 2), (46991, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum372 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum373 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum374 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum372 (mem234 Elkies28.K28Q073.datum372 hm0) ⟨46989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum373 (mem234 Elkies28.K28Q073.datum373 hm1) ⟨46990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum374 (mem234 Elkies28.K28Q073.datum374 hm2) ⟨46991, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141499

namespace Row141500
local instance : Fact (Nat.Prime 572821) := ⟨Elkies28.K28Q073.datum375.prime⟩
noncomputable def split : SplitData 572821 where
  t0 := Elkies28.K28Q073.datum375.translatedRoot
  t1 := Elkies28.K28Q073.datum376.translatedRoot
  t2 := Elkies28.K28Q073.datum377.translatedRoot
  exponent := Elkies28.K28Q073.datum375.exponent
  root0 := Elkies28.K28Q073.datum375.root
  root1 := Elkies28.K28Q073.datum376.root
  root2 := Elkies28.K28Q073.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨46992, by decide⟩ ⟨46993, by decide⟩ ⟨46994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141500) = [(46992, 2), (46993, 2), (46994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum375 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum376 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum377 ∈ Elkies28.K28C234.rawData := by simp [Elkies28.K28C234.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum375 (mem234 Elkies28.K28Q073.datum375 hm0) ⟨46992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum376 (mem234 Elkies28.K28Q073.datum376 hm1) ⟨46993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum377 (mem234 Elkies28.K28Q073.datum377 hm2) ⟨46994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141500

namespace Row141501
local instance : Fact (Nat.Prime 572927) := ⟨Elkies28.K28Q073.datum384.prime⟩
noncomputable def split : SplitData 572927 where
  t0 := Elkies28.K28Q073.datum384.translatedRoot
  t1 := Elkies28.K28Q073.datum385.translatedRoot
  t2 := Elkies28.K28Q073.datum386.translatedRoot
  exponent := Elkies28.K28Q073.datum384.exponent
  root0 := Elkies28.K28Q073.datum384.root
  root1 := Elkies28.K28Q073.datum385.root
  root2 := Elkies28.K28Q073.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47001, by decide⟩ ⟨47002, by decide⟩ ⟨47003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141501) = [(47001, 2), (47002, 2), (47003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum384 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum385 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum386 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum384 (mem235 Elkies28.K28Q073.datum384 hm0) ⟨47001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum385 (mem235 Elkies28.K28Q073.datum385 hm1) ⟨47002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum386 (mem235 Elkies28.K28Q073.datum386 hm2) ⟨47003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141501

namespace Row141502
local instance : Fact (Nat.Prime 573007) := ⟨Elkies28.K28Q073.datum392.prime⟩
noncomputable def split : SplitData 573007 where
  t0 := Elkies28.K28Q073.datum392.translatedRoot
  t1 := Elkies28.K28Q073.datum393.translatedRoot
  t2 := Elkies28.K28Q073.datum394.translatedRoot
  exponent := Elkies28.K28Q073.datum392.exponent
  root0 := Elkies28.K28Q073.datum392.root
  root1 := Elkies28.K28Q073.datum393.root
  root2 := Elkies28.K28Q073.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47009, by decide⟩ ⟨47010, by decide⟩ ⟨47011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141502) = [(47009, 2), (47010, 2), (47011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum392 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum393 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum394 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q073.datum392 (mem235 Elkies28.K28Q073.datum392 hm0) ⟨47009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum393 (mem235 Elkies28.K28Q073.datum393 hm1) ⟨47010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q073.datum394 (mem235 Elkies28.K28Q073.datum394 hm2) ⟨47011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141502

namespace Row141503
local instance : Fact (Nat.Prime 573179) := ⟨Elkies28.K28Q074.datum002.prime⟩
noncomputable def split : SplitData 573179 where
  t0 := Elkies28.K28Q074.datum002.translatedRoot
  t1 := Elkies28.K28Q074.datum003.translatedRoot
  t2 := Elkies28.K28Q074.datum004.translatedRoot
  exponent := Elkies28.K28Q074.datum002.exponent
  root0 := Elkies28.K28Q074.datum002.root
  root1 := Elkies28.K28Q074.datum003.root
  root2 := Elkies28.K28Q074.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47019, by decide⟩ ⟨47020, by decide⟩ ⟨47021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141503) = [(47019, 2), (47020, 2), (47021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum002 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum003 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum004 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum002 (mem235 Elkies28.K28Q074.datum002 hm0) ⟨47019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum003 (mem235 Elkies28.K28Q074.datum003 hm1) ⟨47020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum004 (mem235 Elkies28.K28Q074.datum004 hm2) ⟨47021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141503

namespace Row141504
local instance : Fact (Nat.Prime 573197) := ⟨Elkies28.K28Q074.datum005.prime⟩
noncomputable def split : SplitData 573197 where
  t0 := Elkies28.K28Q074.datum005.translatedRoot
  t1 := Elkies28.K28Q074.datum006.translatedRoot
  t2 := Elkies28.K28Q074.datum007.translatedRoot
  exponent := Elkies28.K28Q074.datum005.exponent
  root0 := Elkies28.K28Q074.datum005.root
  root1 := Elkies28.K28Q074.datum006.root
  root2 := Elkies28.K28Q074.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47022, by decide⟩ ⟨47023, by decide⟩ ⟨47024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141504) = [(47022, 2), (47023, 2), (47024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum005 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum006 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum007 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum005 (mem235 Elkies28.K28Q074.datum005 hm0) ⟨47022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum006 (mem235 Elkies28.K28Q074.datum006 hm1) ⟨47023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum007 (mem235 Elkies28.K28Q074.datum007 hm2) ⟨47024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141504

namespace Row141505
local instance : Fact (Nat.Prime 573277) := ⟨Elkies28.K28Q074.datum009.prime⟩
noncomputable def split : SplitData 573277 where
  t0 := Elkies28.K28Q074.datum009.translatedRoot
  t1 := Elkies28.K28Q074.datum010.translatedRoot
  t2 := Elkies28.K28Q074.datum011.translatedRoot
  exponent := Elkies28.K28Q074.datum009.exponent
  root0 := Elkies28.K28Q074.datum009.root
  root1 := Elkies28.K28Q074.datum010.root
  root2 := Elkies28.K28Q074.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47026, by decide⟩ ⟨47027, by decide⟩ ⟨47028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141505) = [(47026, 2), (47027, 2), (47028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum009 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum010 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum011 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum009 (mem235 Elkies28.K28Q074.datum009 hm0) ⟨47026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum010 (mem235 Elkies28.K28Q074.datum010 hm1) ⟨47027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum011 (mem235 Elkies28.K28Q074.datum011 hm2) ⟨47028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141505

namespace Row141506
local instance : Fact (Nat.Prime 573379) := ⟨Elkies28.K28Q074.datum014.prime⟩
noncomputable def split : SplitData 573379 where
  t0 := Elkies28.K28Q074.datum014.translatedRoot
  t1 := Elkies28.K28Q074.datum015.translatedRoot
  t2 := Elkies28.K28Q074.datum016.translatedRoot
  exponent := Elkies28.K28Q074.datum014.exponent
  root0 := Elkies28.K28Q074.datum014.root
  root1 := Elkies28.K28Q074.datum015.root
  root2 := Elkies28.K28Q074.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47031, by decide⟩ ⟨47032, by decide⟩ ⟨47033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141506) = [(47031, 2), (47032, 2), (47033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum014 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum015 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum016 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum014 (mem235 Elkies28.K28Q074.datum014 hm0) ⟨47031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum015 (mem235 Elkies28.K28Q074.datum015 hm1) ⟨47032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum016 (mem235 Elkies28.K28Q074.datum016 hm2) ⟨47033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141506

namespace Row141507
local instance : Fact (Nat.Prime 573383) := ⟨Elkies28.K28Q074.datum017.prime⟩
noncomputable def split : SplitData 573383 where
  t0 := Elkies28.K28Q074.datum017.translatedRoot
  t1 := Elkies28.K28Q074.datum018.translatedRoot
  t2 := Elkies28.K28Q074.datum019.translatedRoot
  exponent := Elkies28.K28Q074.datum017.exponent
  root0 := Elkies28.K28Q074.datum017.root
  root1 := Elkies28.K28Q074.datum018.root
  root2 := Elkies28.K28Q074.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47034, by decide⟩ ⟨47035, by decide⟩ ⟨47036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141507) = [(47034, 2), (47035, 2), (47036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum017 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum018 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum019 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum017 (mem235 Elkies28.K28Q074.datum017 hm0) ⟨47034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum018 (mem235 Elkies28.K28Q074.datum018 hm1) ⟨47035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum019 (mem235 Elkies28.K28Q074.datum019 hm2) ⟨47036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141507

namespace Row141508
local instance : Fact (Nat.Prime 573673) := ⟨Elkies28.K28Q074.datum031.prime⟩
noncomputable def split : SplitData 573673 where
  t0 := Elkies28.K28Q074.datum031.translatedRoot
  t1 := Elkies28.K28Q074.datum032.translatedRoot
  t2 := Elkies28.K28Q074.datum033.translatedRoot
  exponent := Elkies28.K28Q074.datum031.exponent
  root0 := Elkies28.K28Q074.datum031.root
  root1 := Elkies28.K28Q074.datum032.root
  root2 := Elkies28.K28Q074.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47048, by decide⟩ ⟨47049, by decide⟩ ⟨47050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141508) = [(47048, 2), (47049, 2), (47050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum031 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum032 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum033 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum031 (mem235 Elkies28.K28Q074.datum031 hm0) ⟨47048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum032 (mem235 Elkies28.K28Q074.datum032 hm1) ⟨47049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum033 (mem235 Elkies28.K28Q074.datum033 hm2) ⟨47050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141508

namespace Row141509
local instance : Fact (Nat.Prime 573787) := ⟨Elkies28.K28Q074.datum040.prime⟩
noncomputable def split : SplitData 573787 where
  t0 := Elkies28.K28Q074.datum040.translatedRoot
  t1 := Elkies28.K28Q074.datum041.translatedRoot
  t2 := Elkies28.K28Q074.datum042.translatedRoot
  exponent := Elkies28.K28Q074.datum040.exponent
  root0 := Elkies28.K28Q074.datum040.root
  root1 := Elkies28.K28Q074.datum041.root
  root2 := Elkies28.K28Q074.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47057, by decide⟩ ⟨47058, by decide⟩ ⟨47059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141509) = [(47057, 2), (47058, 2), (47059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum040 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum041 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum042 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum040 (mem235 Elkies28.K28Q074.datum040 hm0) ⟨47057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum041 (mem235 Elkies28.K28Q074.datum041 hm1) ⟨47058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum042 (mem235 Elkies28.K28Q074.datum042 hm2) ⟨47059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141509

namespace Row141510
local instance : Fact (Nat.Prime 573929) := ⟨Elkies28.K28Q074.datum051.prime⟩
noncomputable def split : SplitData 573929 where
  t0 := Elkies28.K28Q074.datum051.translatedRoot
  t1 := Elkies28.K28Q074.datum052.translatedRoot
  t2 := Elkies28.K28Q074.datum053.translatedRoot
  exponent := Elkies28.K28Q074.datum051.exponent
  root0 := Elkies28.K28Q074.datum051.root
  root1 := Elkies28.K28Q074.datum052.root
  root2 := Elkies28.K28Q074.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47068, by decide⟩ ⟨47069, by decide⟩ ⟨47070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141510) = [(47068, 2), (47069, 2), (47070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum051 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum052 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum053 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum051 (mem235 Elkies28.K28Q074.datum051 hm0) ⟨47068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum052 (mem235 Elkies28.K28Q074.datum052 hm1) ⟨47069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum053 (mem235 Elkies28.K28Q074.datum053 hm2) ⟨47070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141510

namespace Row141511
local instance : Fact (Nat.Prime 573973) := ⟨Elkies28.K28Q074.datum057.prime⟩
noncomputable def split : SplitData 573973 where
  t0 := Elkies28.K28Q074.datum057.translatedRoot
  t1 := Elkies28.K28Q074.datum058.translatedRoot
  t2 := Elkies28.K28Q074.datum059.translatedRoot
  exponent := Elkies28.K28Q074.datum057.exponent
  root0 := Elkies28.K28Q074.datum057.root
  root1 := Elkies28.K28Q074.datum058.root
  root2 := Elkies28.K28Q074.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47074, by decide⟩ ⟨47075, by decide⟩ ⟨47076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141511) = [(47074, 2), (47075, 2), (47076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum057 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum058 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum059 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum057 (mem235 Elkies28.K28Q074.datum057 hm0) ⟨47074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum058 (mem235 Elkies28.K28Q074.datum058 hm1) ⟨47075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum059 (mem235 Elkies28.K28Q074.datum059 hm2) ⟨47076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141511

namespace Row141512
local instance : Fact (Nat.Prime 573977) := ⟨Elkies28.K28Q074.datum060.prime⟩
noncomputable def split : SplitData 573977 where
  t0 := Elkies28.K28Q074.datum060.translatedRoot
  t1 := Elkies28.K28Q074.datum061.translatedRoot
  t2 := Elkies28.K28Q074.datum062.translatedRoot
  exponent := Elkies28.K28Q074.datum060.exponent
  root0 := Elkies28.K28Q074.datum060.root
  root1 := Elkies28.K28Q074.datum061.root
  root2 := Elkies28.K28Q074.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47077, by decide⟩ ⟨47078, by decide⟩ ⟨47079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141512) = [(47077, 2), (47078, 2), (47079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum060 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum061 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum062 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum060 (mem235 Elkies28.K28Q074.datum060 hm0) ⟨47077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum061 (mem235 Elkies28.K28Q074.datum061 hm1) ⟨47078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum062 (mem235 Elkies28.K28Q074.datum062 hm2) ⟨47079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141512

namespace Row141513
local instance : Fact (Nat.Prime 574003) := ⟨Elkies28.K28Q074.datum063.prime⟩
noncomputable def split : SplitData 574003 where
  t0 := Elkies28.K28Q074.datum063.translatedRoot
  t1 := Elkies28.K28Q074.datum064.translatedRoot
  t2 := Elkies28.K28Q074.datum065.translatedRoot
  exponent := Elkies28.K28Q074.datum063.exponent
  root0 := Elkies28.K28Q074.datum063.root
  root1 := Elkies28.K28Q074.datum064.root
  root2 := Elkies28.K28Q074.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47080, by decide⟩ ⟨47081, by decide⟩ ⟨47082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141513) = [(47080, 2), (47081, 2), (47082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum063 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum064 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum065 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum063 (mem235 Elkies28.K28Q074.datum063 hm0) ⟨47080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum064 (mem235 Elkies28.K28Q074.datum064 hm1) ⟨47081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum065 (mem235 Elkies28.K28Q074.datum065 hm2) ⟨47082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141513

namespace Row141514
local instance : Fact (Nat.Prime 574031) := ⟨Elkies28.K28Q074.datum066.prime⟩
noncomputable def split : SplitData 574031 where
  t0 := Elkies28.K28Q074.datum066.translatedRoot
  t1 := Elkies28.K28Q074.datum067.translatedRoot
  t2 := Elkies28.K28Q074.datum068.translatedRoot
  exponent := Elkies28.K28Q074.datum066.exponent
  root0 := Elkies28.K28Q074.datum066.root
  root1 := Elkies28.K28Q074.datum067.root
  root2 := Elkies28.K28Q074.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47083, by decide⟩ ⟨47084, by decide⟩ ⟨47085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141514) = [(47083, 2), (47084, 2), (47085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum066 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum067 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum068 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum066 (mem235 Elkies28.K28Q074.datum066 hm0) ⟨47083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum067 (mem235 Elkies28.K28Q074.datum067 hm1) ⟨47084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum068 (mem235 Elkies28.K28Q074.datum068 hm2) ⟨47085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141514

namespace Row141515
local instance : Fact (Nat.Prime 574099) := ⟨Elkies28.K28Q074.datum071.prime⟩
noncomputable def split : SplitData 574099 where
  t0 := Elkies28.K28Q074.datum071.translatedRoot
  t1 := Elkies28.K28Q074.datum072.translatedRoot
  t2 := Elkies28.K28Q074.datum073.translatedRoot
  exponent := Elkies28.K28Q074.datum071.exponent
  root0 := Elkies28.K28Q074.datum071.root
  root1 := Elkies28.K28Q074.datum072.root
  root2 := Elkies28.K28Q074.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47088, by decide⟩ ⟨47089, by decide⟩ ⟨47090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141515) = [(47088, 2), (47089, 2), (47090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum071 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum072 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum073 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum071 (mem235 Elkies28.K28Q074.datum071 hm0) ⟨47088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum072 (mem235 Elkies28.K28Q074.datum072 hm1) ⟨47089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum073 (mem235 Elkies28.K28Q074.datum073 hm2) ⟨47090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141515

namespace Row141516
local instance : Fact (Nat.Prime 574159) := ⟨Elkies28.K28Q074.datum076.prime⟩
noncomputable def split : SplitData 574159 where
  t0 := Elkies28.K28Q074.datum076.translatedRoot
  t1 := Elkies28.K28Q074.datum077.translatedRoot
  t2 := Elkies28.K28Q074.datum078.translatedRoot
  exponent := Elkies28.K28Q074.datum076.exponent
  root0 := Elkies28.K28Q074.datum076.root
  root1 := Elkies28.K28Q074.datum077.root
  root2 := Elkies28.K28Q074.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47093, by decide⟩ ⟨47094, by decide⟩ ⟨47095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141516) = [(47093, 2), (47094, 2), (47095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum076 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum077 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum078 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum076 (mem235 Elkies28.K28Q074.datum076 hm0) ⟨47093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum077 (mem235 Elkies28.K28Q074.datum077 hm1) ⟨47094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum078 (mem235 Elkies28.K28Q074.datum078 hm2) ⟨47095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141516

namespace Row141517
local instance : Fact (Nat.Prime 574261) := ⟨Elkies28.K28Q074.datum083.prime⟩
noncomputable def split : SplitData 574261 where
  t0 := Elkies28.K28Q074.datum083.translatedRoot
  t1 := Elkies28.K28Q074.datum084.translatedRoot
  t2 := Elkies28.K28Q074.datum085.translatedRoot
  exponent := Elkies28.K28Q074.datum083.exponent
  root0 := Elkies28.K28Q074.datum083.root
  root1 := Elkies28.K28Q074.datum084.root
  root2 := Elkies28.K28Q074.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47100, by decide⟩ ⟨47101, by decide⟩ ⟨47102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141517) = [(47100, 2), (47101, 2), (47102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum083 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum084 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum085 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum083 (mem235 Elkies28.K28Q074.datum083 hm0) ⟨47100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum084 (mem235 Elkies28.K28Q074.datum084 hm1) ⟨47101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum085 (mem235 Elkies28.K28Q074.datum085 hm2) ⟨47102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141517

namespace Row141518
local instance : Fact (Nat.Prime 574279) := ⟨Elkies28.K28Q074.datum086.prime⟩
noncomputable def split : SplitData 574279 where
  t0 := Elkies28.K28Q074.datum086.translatedRoot
  t1 := Elkies28.K28Q074.datum087.translatedRoot
  t2 := Elkies28.K28Q074.datum088.translatedRoot
  exponent := Elkies28.K28Q074.datum086.exponent
  root0 := Elkies28.K28Q074.datum086.root
  root1 := Elkies28.K28Q074.datum087.root
  root2 := Elkies28.K28Q074.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47103, by decide⟩ ⟨47104, by decide⟩ ⟨47105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141518) = [(47103, 2), (47104, 2), (47105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum086 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum087 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum088 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum086 (mem235 Elkies28.K28Q074.datum086 hm0) ⟨47103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum087 (mem235 Elkies28.K28Q074.datum087 hm1) ⟨47104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum088 (mem235 Elkies28.K28Q074.datum088 hm2) ⟨47105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141518

namespace Row141519
local instance : Fact (Nat.Prime 574289) := ⟨Elkies28.K28Q074.datum090.prime⟩
noncomputable def split : SplitData 574289 where
  t0 := Elkies28.K28Q074.datum090.translatedRoot
  t1 := Elkies28.K28Q074.datum091.translatedRoot
  t2 := Elkies28.K28Q074.datum092.translatedRoot
  exponent := Elkies28.K28Q074.datum090.exponent
  root0 := Elkies28.K28Q074.datum090.root
  root1 := Elkies28.K28Q074.datum091.root
  root2 := Elkies28.K28Q074.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47107, by decide⟩ ⟨47108, by decide⟩ ⟨47109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141519) = [(47107, 2), (47108, 2), (47109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum090 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum091 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum092 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum090 (mem235 Elkies28.K28Q074.datum090 hm0) ⟨47107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum091 (mem235 Elkies28.K28Q074.datum091 hm1) ⟨47108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum092 (mem235 Elkies28.K28Q074.datum092 hm2) ⟨47109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141519

namespace Row141520
local instance : Fact (Nat.Prime 574297) := ⟨Elkies28.K28Q074.datum093.prime⟩
noncomputable def split : SplitData 574297 where
  t0 := Elkies28.K28Q074.datum093.translatedRoot
  t1 := Elkies28.K28Q074.datum094.translatedRoot
  t2 := Elkies28.K28Q074.datum095.translatedRoot
  exponent := Elkies28.K28Q074.datum093.exponent
  root0 := Elkies28.K28Q074.datum093.root
  root1 := Elkies28.K28Q074.datum094.root
  root2 := Elkies28.K28Q074.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47110, by decide⟩ ⟨47111, by decide⟩ ⟨47112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141520) = [(47110, 2), (47111, 2), (47112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum093 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum094 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum095 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum093 (mem235 Elkies28.K28Q074.datum093 hm0) ⟨47110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum094 (mem235 Elkies28.K28Q074.datum094 hm1) ⟨47111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum095 (mem235 Elkies28.K28Q074.datum095 hm2) ⟨47112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141520

namespace Row141521
local instance : Fact (Nat.Prime 574507) := ⟨Elkies28.K28Q074.datum105.prime⟩
noncomputable def split : SplitData 574507 where
  t0 := Elkies28.K28Q074.datum105.translatedRoot
  t1 := Elkies28.K28Q074.datum106.translatedRoot
  t2 := Elkies28.K28Q074.datum107.translatedRoot
  exponent := Elkies28.K28Q074.datum105.exponent
  root0 := Elkies28.K28Q074.datum105.root
  root1 := Elkies28.K28Q074.datum106.root
  root2 := Elkies28.K28Q074.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47122, by decide⟩ ⟨47123, by decide⟩ ⟨47124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141521) = [(47122, 2), (47123, 2), (47124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum105 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum106 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum107 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum105 (mem235 Elkies28.K28Q074.datum105 hm0) ⟨47122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum106 (mem235 Elkies28.K28Q074.datum106 hm1) ⟨47123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum107 (mem235 Elkies28.K28Q074.datum107 hm2) ⟨47124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141521

namespace Row141522
local instance : Fact (Nat.Prime 574657) := ⟨Elkies28.K28Q074.datum114.prime⟩
noncomputable def split : SplitData 574657 where
  t0 := Elkies28.K28Q074.datum114.translatedRoot
  t1 := Elkies28.K28Q074.datum115.translatedRoot
  t2 := Elkies28.K28Q074.datum116.translatedRoot
  exponent := Elkies28.K28Q074.datum114.exponent
  root0 := Elkies28.K28Q074.datum114.root
  root1 := Elkies28.K28Q074.datum115.root
  root2 := Elkies28.K28Q074.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47131, by decide⟩ ⟨47132, by decide⟩ ⟨47133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141522) = [(47131, 2), (47132, 2), (47133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum114 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum115 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum116 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum114 (mem235 Elkies28.K28Q074.datum114 hm0) ⟨47131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum115 (mem235 Elkies28.K28Q074.datum115 hm1) ⟨47132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum116 (mem235 Elkies28.K28Q074.datum116 hm2) ⟨47133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141522

namespace Row141523
local instance : Fact (Nat.Prime 574699) := ⟨Elkies28.K28Q074.datum119.prime⟩
noncomputable def split : SplitData 574699 where
  t0 := Elkies28.K28Q074.datum119.translatedRoot
  t1 := Elkies28.K28Q074.datum120.translatedRoot
  t2 := Elkies28.K28Q074.datum121.translatedRoot
  exponent := Elkies28.K28Q074.datum119.exponent
  root0 := Elkies28.K28Q074.datum119.root
  root1 := Elkies28.K28Q074.datum120.root
  root2 := Elkies28.K28Q074.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47136, by decide⟩ ⟨47137, by decide⟩ ⟨47138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141523) = [(47136, 2), (47137, 2), (47138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum119 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum120 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum121 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum119 (mem235 Elkies28.K28Q074.datum119 hm0) ⟨47136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum120 (mem235 Elkies28.K28Q074.datum120 hm1) ⟨47137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum121 (mem235 Elkies28.K28Q074.datum121 hm2) ⟨47138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141523

namespace Row141524
local instance : Fact (Nat.Prime 574789) := ⟨Elkies28.K28Q074.datum126.prime⟩
noncomputable def split : SplitData 574789 where
  t0 := Elkies28.K28Q074.datum126.translatedRoot
  t1 := Elkies28.K28Q074.datum127.translatedRoot
  t2 := Elkies28.K28Q074.datum128.translatedRoot
  exponent := Elkies28.K28Q074.datum126.exponent
  root0 := Elkies28.K28Q074.datum126.root
  root1 := Elkies28.K28Q074.datum127.root
  root2 := Elkies28.K28Q074.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47143, by decide⟩ ⟨47144, by decide⟩ ⟨47145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141524) = [(47143, 2), (47144, 2), (47145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum126 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum127 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum128 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum126 (mem235 Elkies28.K28Q074.datum126 hm0) ⟨47143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum127 (mem235 Elkies28.K28Q074.datum127 hm1) ⟨47144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum128 (mem235 Elkies28.K28Q074.datum128 hm2) ⟨47145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141524

namespace Row141525
local instance : Fact (Nat.Prime 574817) := ⟨Elkies28.K28Q074.datum130.prime⟩
noncomputable def split : SplitData 574817 where
  t0 := Elkies28.K28Q074.datum130.translatedRoot
  t1 := Elkies28.K28Q074.datum131.translatedRoot
  t2 := Elkies28.K28Q074.datum132.translatedRoot
  exponent := Elkies28.K28Q074.datum130.exponent
  root0 := Elkies28.K28Q074.datum130.root
  root1 := Elkies28.K28Q074.datum131.root
  root2 := Elkies28.K28Q074.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47147, by decide⟩ ⟨47148, by decide⟩ ⟨47149, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141525) = [(47147, 2), (47148, 2), (47149, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum130 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum131 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum132 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum130 (mem235 Elkies28.K28Q074.datum130 hm0) ⟨47147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum131 (mem235 Elkies28.K28Q074.datum131 hm1) ⟨47148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum132 (mem235 Elkies28.K28Q074.datum132 hm2) ⟨47149, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141525

namespace Row141526
local instance : Fact (Nat.Prime 574907) := ⟨Elkies28.K28Q074.datum133.prime⟩
noncomputable def split : SplitData 574907 where
  t0 := Elkies28.K28Q074.datum133.translatedRoot
  t1 := Elkies28.K28Q074.datum134.translatedRoot
  t2 := Elkies28.K28Q074.datum135.translatedRoot
  exponent := Elkies28.K28Q074.datum133.exponent
  root0 := Elkies28.K28Q074.datum133.root
  root1 := Elkies28.K28Q074.datum134.root
  root2 := Elkies28.K28Q074.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47150, by decide⟩ ⟨47151, by decide⟩ ⟨47152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141526) = [(47150, 2), (47151, 2), (47152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum133 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum134 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum135 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum133 (mem235 Elkies28.K28Q074.datum133 hm0) ⟨47150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum134 (mem235 Elkies28.K28Q074.datum134 hm1) ⟨47151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum135 (mem235 Elkies28.K28Q074.datum135 hm2) ⟨47152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141526

namespace Row141527
local instance : Fact (Nat.Prime 574963) := ⟨Elkies28.K28Q074.datum140.prime⟩
noncomputable def split : SplitData 574963 where
  t0 := Elkies28.K28Q074.datum140.translatedRoot
  t1 := Elkies28.K28Q074.datum141.translatedRoot
  t2 := Elkies28.K28Q074.datum142.translatedRoot
  exponent := Elkies28.K28Q074.datum140.exponent
  root0 := Elkies28.K28Q074.datum140.root
  root1 := Elkies28.K28Q074.datum141.root
  root2 := Elkies28.K28Q074.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47157, by decide⟩ ⟨47158, by decide⟩ ⟨47159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141527) = [(47157, 2), (47158, 2), (47159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum140 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum141 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum142 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum140 (mem235 Elkies28.K28Q074.datum140 hm0) ⟨47157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum141 (mem235 Elkies28.K28Q074.datum141 hm1) ⟨47158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum142 (mem235 Elkies28.K28Q074.datum142 hm2) ⟨47159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141527

namespace Row141528
local instance : Fact (Nat.Prime 575053) := ⟨Elkies28.K28Q074.datum147.prime⟩
noncomputable def split : SplitData 575053 where
  t0 := Elkies28.K28Q074.datum147.translatedRoot
  t1 := Elkies28.K28Q074.datum148.translatedRoot
  t2 := Elkies28.K28Q074.datum149.translatedRoot
  exponent := Elkies28.K28Q074.datum147.exponent
  root0 := Elkies28.K28Q074.datum147.root
  root1 := Elkies28.K28Q074.datum148.root
  root2 := Elkies28.K28Q074.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47164, by decide⟩ ⟨47165, by decide⟩ ⟨47166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141528) = [(47164, 2), (47165, 2), (47166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum147 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum148 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum149 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum147 (mem235 Elkies28.K28Q074.datum147 hm0) ⟨47164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum148 (mem235 Elkies28.K28Q074.datum148 hm1) ⟨47165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum149 (mem235 Elkies28.K28Q074.datum149 hm2) ⟨47166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141528

namespace Row141529
local instance : Fact (Nat.Prime 575129) := ⟨Elkies28.K28Q074.datum153.prime⟩
noncomputable def split : SplitData 575129 where
  t0 := Elkies28.K28Q074.datum153.translatedRoot
  t1 := Elkies28.K28Q074.datum154.translatedRoot
  t2 := Elkies28.K28Q074.datum155.translatedRoot
  exponent := Elkies28.K28Q074.datum153.exponent
  root0 := Elkies28.K28Q074.datum153.root
  root1 := Elkies28.K28Q074.datum154.root
  root2 := Elkies28.K28Q074.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47170, by decide⟩ ⟨47171, by decide⟩ ⟨47172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141529) = [(47170, 2), (47171, 2), (47172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum153 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum154 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum155 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum153 (mem235 Elkies28.K28Q074.datum153 hm0) ⟨47170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum154 (mem235 Elkies28.K28Q074.datum154 hm1) ⟨47171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum155 (mem235 Elkies28.K28Q074.datum155 hm2) ⟨47172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141529

namespace Row141530
local instance : Fact (Nat.Prime 575173) := ⟨Elkies28.K28Q074.datum158.prime⟩
noncomputable def split : SplitData 575173 where
  t0 := Elkies28.K28Q074.datum158.translatedRoot
  t1 := Elkies28.K28Q074.datum159.translatedRoot
  t2 := Elkies28.K28Q074.datum160.translatedRoot
  exponent := Elkies28.K28Q074.datum158.exponent
  root0 := Elkies28.K28Q074.datum158.root
  root1 := Elkies28.K28Q074.datum159.root
  root2 := Elkies28.K28Q074.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47175, by decide⟩ ⟨47176, by decide⟩ ⟨47177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141530) = [(47175, 2), (47176, 2), (47177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum158 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum159 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum160 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum158 (mem235 Elkies28.K28Q074.datum158 hm0) ⟨47175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum159 (mem235 Elkies28.K28Q074.datum159 hm1) ⟨47176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum160 (mem235 Elkies28.K28Q074.datum160 hm2) ⟨47177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141530

namespace Row141531
local instance : Fact (Nat.Prime 575177) := ⟨Elkies28.K28Q074.datum161.prime⟩
noncomputable def split : SplitData 575177 where
  t0 := Elkies28.K28Q074.datum161.translatedRoot
  t1 := Elkies28.K28Q074.datum162.translatedRoot
  t2 := Elkies28.K28Q074.datum163.translatedRoot
  exponent := Elkies28.K28Q074.datum161.exponent
  root0 := Elkies28.K28Q074.datum161.root
  root1 := Elkies28.K28Q074.datum162.root
  root2 := Elkies28.K28Q074.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47178, by decide⟩ ⟨47179, by decide⟩ ⟨47180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141531) = [(47178, 2), (47179, 2), (47180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum161 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum162 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum163 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum161 (mem235 Elkies28.K28Q074.datum161 hm0) ⟨47178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum162 (mem235 Elkies28.K28Q074.datum162 hm1) ⟨47179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum163 (mem235 Elkies28.K28Q074.datum163 hm2) ⟨47180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141531

namespace Row141532
local instance : Fact (Nat.Prime 575257) := ⟨Elkies28.K28Q074.datum168.prime⟩
noncomputable def split : SplitData 575257 where
  t0 := Elkies28.K28Q074.datum168.translatedRoot
  t1 := Elkies28.K28Q074.datum169.translatedRoot
  t2 := Elkies28.K28Q074.datum170.translatedRoot
  exponent := Elkies28.K28Q074.datum168.exponent
  root0 := Elkies28.K28Q074.datum168.root
  root1 := Elkies28.K28Q074.datum169.root
  root2 := Elkies28.K28Q074.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47185, by decide⟩ ⟨47186, by decide⟩ ⟨47187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141532) = [(47185, 2), (47186, 2), (47187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum168 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum169 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum170 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum168 (mem235 Elkies28.K28Q074.datum168 hm0) ⟨47185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum169 (mem235 Elkies28.K28Q074.datum169 hm1) ⟨47186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum170 (mem235 Elkies28.K28Q074.datum170 hm2) ⟨47187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141532

namespace Row141533
local instance : Fact (Nat.Prime 575513) := ⟨Elkies28.K28Q074.datum178.prime⟩
noncomputable def split : SplitData 575513 where
  t0 := Elkies28.K28Q074.datum178.translatedRoot
  t1 := Elkies28.K28Q074.datum179.translatedRoot
  t2 := Elkies28.K28Q074.datum180.translatedRoot
  exponent := Elkies28.K28Q074.datum178.exponent
  root0 := Elkies28.K28Q074.datum178.root
  root1 := Elkies28.K28Q074.datum179.root
  root2 := Elkies28.K28Q074.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47195, by decide⟩ ⟨47196, by decide⟩ ⟨47197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141533) = [(47195, 2), (47196, 2), (47197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum178 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum179 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum180 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum178 (mem235 Elkies28.K28Q074.datum178 hm0) ⟨47195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum179 (mem235 Elkies28.K28Q074.datum179 hm1) ⟨47196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum180 (mem235 Elkies28.K28Q074.datum180 hm2) ⟨47197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141533

namespace Row141534
local instance : Fact (Nat.Prime 575573) := ⟨Elkies28.K28Q074.datum181.prime⟩
noncomputable def split : SplitData 575573 where
  t0 := Elkies28.K28Q074.datum181.translatedRoot
  t1 := Elkies28.K28Q074.datum182.translatedRoot
  t2 := Elkies28.K28Q074.datum183.translatedRoot
  exponent := Elkies28.K28Q074.datum181.exponent
  root0 := Elkies28.K28Q074.datum181.root
  root1 := Elkies28.K28Q074.datum182.root
  root2 := Elkies28.K28Q074.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47198, by decide⟩ ⟨47199, by decide⟩ ⟨47200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141534) = [(47198, 2), (47199, 2), (47200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum181 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum182 ∈ Elkies28.K28C235.rawData := by simp [Elkies28.K28C235.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum183 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum181 (mem235 Elkies28.K28Q074.datum181 hm0) ⟨47198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum182 (mem235 Elkies28.K28Q074.datum182 hm1) ⟨47199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum183 (mem236 Elkies28.K28Q074.datum183 hm2) ⟨47200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141534

namespace Row141535
local instance : Fact (Nat.Prime 575623) := ⟨Elkies28.K28Q074.datum188.prime⟩
noncomputable def split : SplitData 575623 where
  t0 := Elkies28.K28Q074.datum188.translatedRoot
  t1 := Elkies28.K28Q074.datum189.translatedRoot
  t2 := Elkies28.K28Q074.datum190.translatedRoot
  exponent := Elkies28.K28Q074.datum188.exponent
  root0 := Elkies28.K28Q074.datum188.root
  root1 := Elkies28.K28Q074.datum189.root
  root2 := Elkies28.K28Q074.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47205, by decide⟩ ⟨47206, by decide⟩ ⟨47207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141535) = [(47205, 2), (47206, 2), (47207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum188 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum189 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum190 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum188 (mem236 Elkies28.K28Q074.datum188 hm0) ⟨47205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum189 (mem236 Elkies28.K28Q074.datum189 hm1) ⟨47206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum190 (mem236 Elkies28.K28Q074.datum190 hm2) ⟨47207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141535

namespace Row141536
local instance : Fact (Nat.Prime 575647) := ⟨Elkies28.K28Q074.datum191.prime⟩
noncomputable def split : SplitData 575647 where
  t0 := Elkies28.K28Q074.datum191.translatedRoot
  t1 := Elkies28.K28Q074.datum192.translatedRoot
  t2 := Elkies28.K28Q074.datum193.translatedRoot
  exponent := Elkies28.K28Q074.datum191.exponent
  root0 := Elkies28.K28Q074.datum191.root
  root1 := Elkies28.K28Q074.datum192.root
  root2 := Elkies28.K28Q074.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47208, by decide⟩ ⟨47209, by decide⟩ ⟨47210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141536) = [(47208, 2), (47209, 2), (47210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum191 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum192 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum193 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum191 (mem236 Elkies28.K28Q074.datum191 hm0) ⟨47208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum192 (mem236 Elkies28.K28Q074.datum192 hm1) ⟨47209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum193 (mem236 Elkies28.K28Q074.datum193 hm2) ⟨47210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141536

namespace Row141537
local instance : Fact (Nat.Prime 575651) := ⟨Elkies28.K28Q074.datum194.prime⟩
noncomputable def split : SplitData 575651 where
  t0 := Elkies28.K28Q074.datum194.translatedRoot
  t1 := Elkies28.K28Q074.datum195.translatedRoot
  t2 := Elkies28.K28Q074.datum196.translatedRoot
  exponent := Elkies28.K28Q074.datum194.exponent
  root0 := Elkies28.K28Q074.datum194.root
  root1 := Elkies28.K28Q074.datum195.root
  root2 := Elkies28.K28Q074.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47211, by decide⟩ ⟨47212, by decide⟩ ⟨47213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141537) = [(47211, 2), (47212, 2), (47213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum194 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum195 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum196 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum194 (mem236 Elkies28.K28Q074.datum194 hm0) ⟨47211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum195 (mem236 Elkies28.K28Q074.datum195 hm1) ⟨47212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum196 (mem236 Elkies28.K28Q074.datum196 hm2) ⟨47213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141537

namespace Row141538
local instance : Fact (Nat.Prime 575669) := ⟨Elkies28.K28Q074.datum197.prime⟩
noncomputable def split : SplitData 575669 where
  t0 := Elkies28.K28Q074.datum197.translatedRoot
  t1 := Elkies28.K28Q074.datum198.translatedRoot
  t2 := Elkies28.K28Q074.datum199.translatedRoot
  exponent := Elkies28.K28Q074.datum197.exponent
  root0 := Elkies28.K28Q074.datum197.root
  root1 := Elkies28.K28Q074.datum198.root
  root2 := Elkies28.K28Q074.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47214, by decide⟩ ⟨47215, by decide⟩ ⟨47216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141538) = [(47214, 2), (47215, 2), (47216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum197 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum198 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum199 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum197 (mem236 Elkies28.K28Q074.datum197 hm0) ⟨47214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum198 (mem236 Elkies28.K28Q074.datum198 hm1) ⟨47215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum199 (mem236 Elkies28.K28Q074.datum199 hm2) ⟨47216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141538

namespace Row141539
local instance : Fact (Nat.Prime 575699) := ⟨Elkies28.K28Q074.datum202.prime⟩
noncomputable def split : SplitData 575699 where
  t0 := Elkies28.K28Q074.datum202.translatedRoot
  t1 := Elkies28.K28Q074.datum203.translatedRoot
  t2 := Elkies28.K28Q074.datum204.translatedRoot
  exponent := Elkies28.K28Q074.datum202.exponent
  root0 := Elkies28.K28Q074.datum202.root
  root1 := Elkies28.K28Q074.datum203.root
  root2 := Elkies28.K28Q074.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47219, by decide⟩ ⟨47220, by decide⟩ ⟨47221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141539) = [(47219, 2), (47220, 2), (47221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum202 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum203 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum204 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum202 (mem236 Elkies28.K28Q074.datum202 hm0) ⟨47219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum203 (mem236 Elkies28.K28Q074.datum203 hm1) ⟨47220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum204 (mem236 Elkies28.K28Q074.datum204 hm2) ⟨47221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141539

namespace Row141540
local instance : Fact (Nat.Prime 575747) := ⟨Elkies28.K28Q074.datum206.prime⟩
noncomputable def split : SplitData 575747 where
  t0 := Elkies28.K28Q074.datum206.translatedRoot
  t1 := Elkies28.K28Q074.datum207.translatedRoot
  t2 := Elkies28.K28Q074.datum208.translatedRoot
  exponent := Elkies28.K28Q074.datum206.exponent
  root0 := Elkies28.K28Q074.datum206.root
  root1 := Elkies28.K28Q074.datum207.root
  root2 := Elkies28.K28Q074.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47223, by decide⟩ ⟨47224, by decide⟩ ⟨47225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141540) = [(47223, 2), (47224, 2), (47225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum206 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum207 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum208 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum206 (mem236 Elkies28.K28Q074.datum206 hm0) ⟨47223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum207 (mem236 Elkies28.K28Q074.datum207 hm1) ⟨47224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum208 (mem236 Elkies28.K28Q074.datum208 hm2) ⟨47225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141540

namespace Row141541
local instance : Fact (Nat.Prime 575821) := ⟨Elkies28.K28Q074.datum212.prime⟩
noncomputable def split : SplitData 575821 where
  t0 := Elkies28.K28Q074.datum212.translatedRoot
  t1 := Elkies28.K28Q074.datum213.translatedRoot
  t2 := Elkies28.K28Q074.datum214.translatedRoot
  exponent := Elkies28.K28Q074.datum212.exponent
  root0 := Elkies28.K28Q074.datum212.root
  root1 := Elkies28.K28Q074.datum213.root
  root2 := Elkies28.K28Q074.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47229, by decide⟩ ⟨47230, by decide⟩ ⟨47231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141541) = [(47229, 2), (47230, 2), (47231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum212 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum213 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum214 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum212 (mem236 Elkies28.K28Q074.datum212 hm0) ⟨47229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum213 (mem236 Elkies28.K28Q074.datum213 hm1) ⟨47230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum214 (mem236 Elkies28.K28Q074.datum214 hm2) ⟨47231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141541

namespace Row141542
local instance : Fact (Nat.Prime 575837) := ⟨Elkies28.K28Q074.datum215.prime⟩
noncomputable def split : SplitData 575837 where
  t0 := Elkies28.K28Q074.datum215.translatedRoot
  t1 := Elkies28.K28Q074.datum216.translatedRoot
  t2 := Elkies28.K28Q074.datum217.translatedRoot
  exponent := Elkies28.K28Q074.datum215.exponent
  root0 := Elkies28.K28Q074.datum215.root
  root1 := Elkies28.K28Q074.datum216.root
  root2 := Elkies28.K28Q074.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47232, by decide⟩ ⟨47233, by decide⟩ ⟨47234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141542) = [(47232, 2), (47233, 2), (47234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum215 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum216 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum217 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum215 (mem236 Elkies28.K28Q074.datum215 hm0) ⟨47232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum216 (mem236 Elkies28.K28Q074.datum216 hm1) ⟨47233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum217 (mem236 Elkies28.K28Q074.datum217 hm2) ⟨47234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141542

namespace Row141543
local instance : Fact (Nat.Prime 575867) := ⟨Elkies28.K28Q074.datum220.prime⟩
noncomputable def split : SplitData 575867 where
  t0 := Elkies28.K28Q074.datum220.translatedRoot
  t1 := Elkies28.K28Q074.datum221.translatedRoot
  t2 := Elkies28.K28Q074.datum222.translatedRoot
  exponent := Elkies28.K28Q074.datum220.exponent
  root0 := Elkies28.K28Q074.datum220.root
  root1 := Elkies28.K28Q074.datum221.root
  root2 := Elkies28.K28Q074.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47237, by decide⟩ ⟨47238, by decide⟩ ⟨47239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141543) = [(47237, 2), (47238, 2), (47239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum220 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum221 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum222 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum220 (mem236 Elkies28.K28Q074.datum220 hm0) ⟨47237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum221 (mem236 Elkies28.K28Q074.datum221 hm1) ⟨47238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum222 (mem236 Elkies28.K28Q074.datum222 hm2) ⟨47239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141543

namespace Row141544
local instance : Fact (Nat.Prime 575903) := ⟨Elkies28.K28Q074.datum224.prime⟩
noncomputable def split : SplitData 575903 where
  t0 := Elkies28.K28Q074.datum224.translatedRoot
  t1 := Elkies28.K28Q074.datum225.translatedRoot
  t2 := Elkies28.K28Q074.datum226.translatedRoot
  exponent := Elkies28.K28Q074.datum224.exponent
  root0 := Elkies28.K28Q074.datum224.root
  root1 := Elkies28.K28Q074.datum225.root
  root2 := Elkies28.K28Q074.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47241, by decide⟩ ⟨47242, by decide⟩ ⟨47243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141544) = [(47241, 2), (47242, 2), (47243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum224 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum225 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum226 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum224 (mem236 Elkies28.K28Q074.datum224 hm0) ⟨47241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum225 (mem236 Elkies28.K28Q074.datum225 hm1) ⟨47242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum226 (mem236 Elkies28.K28Q074.datum226 hm2) ⟨47243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141544

namespace Row141545
local instance : Fact (Nat.Prime 575987) := ⟨Elkies28.K28Q074.datum231.prime⟩
noncomputable def split : SplitData 575987 where
  t0 := Elkies28.K28Q074.datum231.translatedRoot
  t1 := Elkies28.K28Q074.datum232.translatedRoot
  t2 := Elkies28.K28Q074.datum233.translatedRoot
  exponent := Elkies28.K28Q074.datum231.exponent
  root0 := Elkies28.K28Q074.datum231.root
  root1 := Elkies28.K28Q074.datum232.root
  root2 := Elkies28.K28Q074.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47248, by decide⟩ ⟨47249, by decide⟩ ⟨47250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141545) = [(47248, 2), (47249, 2), (47250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum231 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum232 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum233 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum231 (mem236 Elkies28.K28Q074.datum231 hm0) ⟨47248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum232 (mem236 Elkies28.K28Q074.datum232 hm1) ⟨47249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum233 (mem236 Elkies28.K28Q074.datum233 hm2) ⟨47250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141545

namespace Row141546
local instance : Fact (Nat.Prime 576019) := ⟨Elkies28.K28Q074.datum235.prime⟩
noncomputable def split : SplitData 576019 where
  t0 := Elkies28.K28Q074.datum235.translatedRoot
  t1 := Elkies28.K28Q074.datum236.translatedRoot
  t2 := Elkies28.K28Q074.datum237.translatedRoot
  exponent := Elkies28.K28Q074.datum235.exponent
  root0 := Elkies28.K28Q074.datum235.root
  root1 := Elkies28.K28Q074.datum236.root
  root2 := Elkies28.K28Q074.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47252, by decide⟩ ⟨47253, by decide⟩ ⟨47254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141546) = [(47252, 2), (47253, 2), (47254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum235 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum236 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum237 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum235 (mem236 Elkies28.K28Q074.datum235 hm0) ⟨47252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum236 (mem236 Elkies28.K28Q074.datum236 hm1) ⟨47253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum237 (mem236 Elkies28.K28Q074.datum237 hm2) ⟨47254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141546

namespace Row141547
local instance : Fact (Nat.Prime 576167) := ⟨Elkies28.K28Q074.datum244.prime⟩
noncomputable def split : SplitData 576167 where
  t0 := Elkies28.K28Q074.datum244.translatedRoot
  t1 := Elkies28.K28Q074.datum245.translatedRoot
  t2 := Elkies28.K28Q074.datum246.translatedRoot
  exponent := Elkies28.K28Q074.datum244.exponent
  root0 := Elkies28.K28Q074.datum244.root
  root1 := Elkies28.K28Q074.datum245.root
  root2 := Elkies28.K28Q074.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47261, by decide⟩ ⟨47262, by decide⟩ ⟨47263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141547) = [(47261, 2), (47262, 2), (47263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum244 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum245 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum246 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum244 (mem236 Elkies28.K28Q074.datum244 hm0) ⟨47261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum245 (mem236 Elkies28.K28Q074.datum245 hm1) ⟨47262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum246 (mem236 Elkies28.K28Q074.datum246 hm2) ⟨47263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141547

def part000 : List (Fin 149155) := [rowFin 141448, rowFin 141449, rowFin 141450, rowFin 141451, rowFin 141452, rowFin 141453, rowFin 141454, rowFin 141455, rowFin 141456, rowFin 141457]

def part001 : List (Fin 149155) := [rowFin 141458, rowFin 141459, rowFin 141460, rowFin 141461, rowFin 141462, rowFin 141463, rowFin 141464, rowFin 141465, rowFin 141466, rowFin 141467]

def part002 : List (Fin 149155) := [rowFin 141468, rowFin 141469, rowFin 141470, rowFin 141471, rowFin 141472, rowFin 141473, rowFin 141474, rowFin 141475, rowFin 141476, rowFin 141477]

def part003 : List (Fin 149155) := [rowFin 141478, rowFin 141479, rowFin 141480, rowFin 141481, rowFin 141482, rowFin 141483, rowFin 141484, rowFin 141485, rowFin 141486, rowFin 141487]

def part004 : List (Fin 149155) := [rowFin 141488, rowFin 141489, rowFin 141490, rowFin 141491, rowFin 141492, rowFin 141493, rowFin 141494, rowFin 141495, rowFin 141496, rowFin 141497]

def part005 : List (Fin 149155) := [rowFin 141498, rowFin 141499, rowFin 141500, rowFin 141501, rowFin 141502, rowFin 141503, rowFin 141504, rowFin 141505, rowFin 141506, rowFin 141507]

def part006 : List (Fin 149155) := [rowFin 141508, rowFin 141509, rowFin 141510, rowFin 141511, rowFin 141512, rowFin 141513, rowFin 141514, rowFin 141515, rowFin 141516, rowFin 141517]

def part007 : List (Fin 149155) := [rowFin 141518, rowFin 141519, rowFin 141520, rowFin 141521, rowFin 141522, rowFin 141523, rowFin 141524, rowFin 141525, rowFin 141526, rowFin 141527]

def part008 : List (Fin 149155) := [rowFin 141528, rowFin 141529, rowFin 141530, rowFin 141531, rowFin 141532, rowFin 141533, rowFin 141534, rowFin 141535, rowFin 141536, rowFin 141537]

def part009 : List (Fin 149155) := [rowFin 141538, rowFin 141539, rowFin 141540, rowFin 141541, rowFin 141542, rowFin 141543, rowFin 141544, rowFin 141545, rowFin 141546, rowFin 141547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141448.done (And.intro Row141449.done (And.intro Row141450.done (And.intro Row141451.done (And.intro Row141452.done (And.intro Row141453.done (And.intro Row141454.done (And.intro Row141455.done (And.intro Row141456.done (Row141457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141458.done (And.intro Row141459.done (And.intro Row141460.done (And.intro Row141461.done (And.intro Row141462.done (And.intro Row141463.done (And.intro Row141464.done (And.intro Row141465.done (And.intro Row141466.done (Row141467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141468.done (And.intro Row141469.done (And.intro Row141470.done (And.intro Row141471.done (And.intro Row141472.done (And.intro Row141473.done (And.intro Row141474.done (And.intro Row141475.done (And.intro Row141476.done (Row141477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141478.done (And.intro Row141479.done (And.intro Row141480.done (And.intro Row141481.done (And.intro Row141482.done (And.intro Row141483.done (And.intro Row141484.done (And.intro Row141485.done (And.intro Row141486.done (Row141487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141488.done (And.intro Row141489.done (And.intro Row141490.done (And.intro Row141491.done (And.intro Row141492.done (And.intro Row141493.done (And.intro Row141494.done (And.intro Row141495.done (And.intro Row141496.done (Row141497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141498.done (And.intro Row141499.done (And.intro Row141500.done (And.intro Row141501.done (And.intro Row141502.done (And.intro Row141503.done (And.intro Row141504.done (And.intro Row141505.done (And.intro Row141506.done (Row141507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141508.done (And.intro Row141509.done (And.intro Row141510.done (And.intro Row141511.done (And.intro Row141512.done (And.intro Row141513.done (And.intro Row141514.done (And.intro Row141515.done (And.intro Row141516.done (Row141517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141518.done (And.intro Row141519.done (And.intro Row141520.done (And.intro Row141521.done (And.intro Row141522.done (And.intro Row141523.done (And.intro Row141524.done (And.intro Row141525.done (And.intro Row141526.done (Row141527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141528.done (And.intro Row141529.done (And.intro Row141530.done (And.intro Row141531.done (And.intro Row141532.done (And.intro Row141533.done (And.intro Row141534.done (And.intro Row141535.done (And.intro Row141536.done (Row141537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141538.done (And.intro Row141539.done (And.intro Row141540.done (And.intro Row141541.done (And.intro Row141542.done (And.intro Row141543.done (And.intro Row141544.done (And.intro Row141545.done (And.intro Row141546.done (Row141547.done)))))))))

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
end Elkies28.ScalarShards.G079
