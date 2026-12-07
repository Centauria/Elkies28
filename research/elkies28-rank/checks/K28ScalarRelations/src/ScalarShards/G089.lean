import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z005
import roots.K28Z006

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G089
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem263 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C263.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N032.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem264 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C264.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))

private lemma mem265 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C265.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem266 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C266.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem267 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C267.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N033.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

namespace Row142448
local instance : Fact (Nat.Prime 650543) := ⟨Elkies28.K28Z005.datum315.prime⟩
noncomputable def split : SplitData 650543 where
  t0 := Elkies28.K28Z005.datum315.translatedRoot
  t1 := Elkies28.K28Z005.datum316.translatedRoot
  t2 := Elkies28.K28Z005.datum317.translatedRoot
  exponent := Elkies28.K28Z005.datum315.exponent
  root0 := Elkies28.K28Z005.datum315.root
  root1 := Elkies28.K28Z005.datum316.root
  root2 := Elkies28.K28Z005.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52732, by decide⟩ ⟨52733, by decide⟩ ⟨52734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142448) = [(52732, 2), (52733, 2), (52734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum315 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum316 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum317 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum315 (mem263 Elkies28.K28Z005.datum315 hm0) ⟨52732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum316 (mem263 Elkies28.K28Z005.datum316 hm1) ⟨52733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum317 (mem263 Elkies28.K28Z005.datum317 hm2) ⟨52734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142448

namespace Row142449
local instance : Fact (Nat.Prime 650627) := ⟨Elkies28.K28Z005.datum322.prime⟩
noncomputable def split : SplitData 650627 where
  t0 := Elkies28.K28Z005.datum322.translatedRoot
  t1 := Elkies28.K28Z005.datum323.translatedRoot
  t2 := Elkies28.K28Z005.datum324.translatedRoot
  exponent := Elkies28.K28Z005.datum322.exponent
  root0 := Elkies28.K28Z005.datum322.root
  root1 := Elkies28.K28Z005.datum323.root
  root2 := Elkies28.K28Z005.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52739, by decide⟩ ⟨52740, by decide⟩ ⟨52741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142449) = [(52739, 2), (52740, 2), (52741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum322 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum323 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum324 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum322 (mem263 Elkies28.K28Z005.datum322 hm0) ⟨52739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum323 (mem263 Elkies28.K28Z005.datum323 hm1) ⟨52740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum324 (mem263 Elkies28.K28Z005.datum324 hm2) ⟨52741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142449

namespace Row142450
local instance : Fact (Nat.Prime 650759) := ⟨Elkies28.K28Z005.datum326.prime⟩
noncomputable def split : SplitData 650759 where
  t0 := Elkies28.K28Z005.datum326.translatedRoot
  t1 := Elkies28.K28Z005.datum327.translatedRoot
  t2 := Elkies28.K28Z005.datum328.translatedRoot
  exponent := Elkies28.K28Z005.datum326.exponent
  root0 := Elkies28.K28Z005.datum326.root
  root1 := Elkies28.K28Z005.datum327.root
  root2 := Elkies28.K28Z005.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52743, by decide⟩ ⟨52744, by decide⟩ ⟨52745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142450) = [(52743, 2), (52744, 2), (52745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum326 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum327 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum328 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum326 (mem263 Elkies28.K28Z005.datum326 hm0) ⟨52743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum327 (mem263 Elkies28.K28Z005.datum327 hm1) ⟨52744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum328 (mem263 Elkies28.K28Z005.datum328 hm2) ⟨52745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142450

namespace Row142451
local instance : Fact (Nat.Prime 650813) := ⟨Elkies28.K28Z005.datum331.prime⟩
noncomputable def split : SplitData 650813 where
  t0 := Elkies28.K28Z005.datum331.translatedRoot
  t1 := Elkies28.K28Z005.datum332.translatedRoot
  t2 := Elkies28.K28Z005.datum333.translatedRoot
  exponent := Elkies28.K28Z005.datum331.exponent
  root0 := Elkies28.K28Z005.datum331.root
  root1 := Elkies28.K28Z005.datum332.root
  root2 := Elkies28.K28Z005.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52748, by decide⟩ ⟨52749, by decide⟩ ⟨52750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142451) = [(52748, 2), (52749, 2), (52750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum331 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum332 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum333 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum331 (mem263 Elkies28.K28Z005.datum331 hm0) ⟨52748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum332 (mem263 Elkies28.K28Z005.datum332 hm1) ⟨52749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum333 (mem263 Elkies28.K28Z005.datum333 hm2) ⟨52750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142451

namespace Row142452
local instance : Fact (Nat.Prime 651071) := ⟨Elkies28.K28Z005.datum346.prime⟩
noncomputable def split : SplitData 651071 where
  t0 := Elkies28.K28Z005.datum346.translatedRoot
  t1 := Elkies28.K28Z005.datum347.translatedRoot
  t2 := Elkies28.K28Z005.datum348.translatedRoot
  exponent := Elkies28.K28Z005.datum346.exponent
  root0 := Elkies28.K28Z005.datum346.root
  root1 := Elkies28.K28Z005.datum347.root
  root2 := Elkies28.K28Z005.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52763, by decide⟩ ⟨52764, by decide⟩ ⟨52765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142452) = [(52763, 2), (52764, 2), (52765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum346 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum347 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum348 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum346 (mem263 Elkies28.K28Z005.datum346 hm0) ⟨52763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum347 (mem263 Elkies28.K28Z005.datum347 hm1) ⟨52764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum348 (mem263 Elkies28.K28Z005.datum348 hm2) ⟨52765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142452

namespace Row142453
local instance : Fact (Nat.Prime 651239) := ⟨Elkies28.K28Z005.datum358.prime⟩
noncomputable def split : SplitData 651239 where
  t0 := Elkies28.K28Z005.datum358.translatedRoot
  t1 := Elkies28.K28Z005.datum359.translatedRoot
  t2 := Elkies28.K28Z005.datum360.translatedRoot
  exponent := Elkies28.K28Z005.datum358.exponent
  root0 := Elkies28.K28Z005.datum358.root
  root1 := Elkies28.K28Z005.datum359.root
  root2 := Elkies28.K28Z005.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52775, by decide⟩ ⟨52776, by decide⟩ ⟨52777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142453) = [(52775, 2), (52776, 2), (52777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum358 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum359 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum360 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum358 (mem263 Elkies28.K28Z005.datum358 hm0) ⟨52775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum359 (mem263 Elkies28.K28Z005.datum359 hm1) ⟨52776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum360 (mem263 Elkies28.K28Z005.datum360 hm2) ⟨52777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142453

namespace Row142454
local instance : Fact (Nat.Prime 651251) := ⟨Elkies28.K28Z005.datum361.prime⟩
noncomputable def split : SplitData 651251 where
  t0 := Elkies28.K28Z005.datum361.translatedRoot
  t1 := Elkies28.K28Z005.datum362.translatedRoot
  t2 := Elkies28.K28Z005.datum363.translatedRoot
  exponent := Elkies28.K28Z005.datum361.exponent
  root0 := Elkies28.K28Z005.datum361.root
  root1 := Elkies28.K28Z005.datum362.root
  root2 := Elkies28.K28Z005.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52778, by decide⟩ ⟨52779, by decide⟩ ⟨52780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142454) = [(52778, 2), (52779, 2), (52780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum361 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum362 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum363 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum361 (mem263 Elkies28.K28Z005.datum361 hm0) ⟨52778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum362 (mem263 Elkies28.K28Z005.datum362 hm1) ⟨52779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum363 (mem263 Elkies28.K28Z005.datum363 hm2) ⟨52780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142454

namespace Row142455
local instance : Fact (Nat.Prime 651587) := ⟨Elkies28.K28Z005.datum376.prime⟩
noncomputable def split : SplitData 651587 where
  t0 := Elkies28.K28Z005.datum376.translatedRoot
  t1 := Elkies28.K28Z005.datum377.translatedRoot
  t2 := Elkies28.K28Z005.datum378.translatedRoot
  exponent := Elkies28.K28Z005.datum376.exponent
  root0 := Elkies28.K28Z005.datum376.root
  root1 := Elkies28.K28Z005.datum377.root
  root2 := Elkies28.K28Z005.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52793, by decide⟩ ⟨52794, by decide⟩ ⟨52795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142455) = [(52793, 2), (52794, 2), (52795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum376 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum377 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum378 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum376 (mem263 Elkies28.K28Z005.datum376 hm0) ⟨52793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum377 (mem263 Elkies28.K28Z005.datum377 hm1) ⟨52794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum378 (mem263 Elkies28.K28Z005.datum378 hm2) ⟨52795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142455

namespace Row142456
local instance : Fact (Nat.Prime 651689) := ⟨Elkies28.K28Z005.datum382.prime⟩
noncomputable def split : SplitData 651689 where
  t0 := Elkies28.K28Z005.datum382.translatedRoot
  t1 := Elkies28.K28Z005.datum383.translatedRoot
  t2 := Elkies28.K28Z005.datum384.translatedRoot
  exponent := Elkies28.K28Z005.datum382.exponent
  root0 := Elkies28.K28Z005.datum382.root
  root1 := Elkies28.K28Z005.datum383.root
  root2 := Elkies28.K28Z005.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52799, by decide⟩ ⟨52800, by decide⟩ ⟨52801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142456) = [(52799, 2), (52800, 2), (52801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum382 ∈ Elkies28.K28C263.rawData := by simp [Elkies28.K28C263.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum383 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum384 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum382 (mem263 Elkies28.K28Z005.datum382 hm0) ⟨52799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum383 (mem264 Elkies28.K28Z005.datum383 hm1) ⟨52800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum384 (mem264 Elkies28.K28Z005.datum384 hm2) ⟨52801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142456

namespace Row142457
local instance : Fact (Nat.Prime 651731) := ⟨Elkies28.K28Z005.datum386.prime⟩
noncomputable def split : SplitData 651731 where
  t0 := Elkies28.K28Z005.datum386.translatedRoot
  t1 := Elkies28.K28Z005.datum387.translatedRoot
  t2 := Elkies28.K28Z005.datum388.translatedRoot
  exponent := Elkies28.K28Z005.datum386.exponent
  root0 := Elkies28.K28Z005.datum386.root
  root1 := Elkies28.K28Z005.datum387.root
  root2 := Elkies28.K28Z005.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52803, by decide⟩ ⟨52804, by decide⟩ ⟨52805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142457) = [(52803, 2), (52804, 2), (52805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum386 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum387 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum388 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum386 (mem264 Elkies28.K28Z005.datum386 hm0) ⟨52803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum387 (mem264 Elkies28.K28Z005.datum387 hm1) ⟨52804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum388 (mem264 Elkies28.K28Z005.datum388 hm2) ⟨52805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142457

namespace Row142458
local instance : Fact (Nat.Prime 651793) := ⟨Elkies28.K28Z005.datum391.prime⟩
noncomputable def split : SplitData 651793 where
  t0 := Elkies28.K28Z005.datum391.translatedRoot
  t1 := Elkies28.K28Z005.datum392.translatedRoot
  t2 := Elkies28.K28Z005.datum393.translatedRoot
  exponent := Elkies28.K28Z005.datum391.exponent
  root0 := Elkies28.K28Z005.datum391.root
  root1 := Elkies28.K28Z005.datum392.root
  root2 := Elkies28.K28Z005.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52808, by decide⟩ ⟨52809, by decide⟩ ⟨52810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142458) = [(52808, 2), (52809, 2), (52810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum391 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum392 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum393 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum391 (mem264 Elkies28.K28Z005.datum391 hm0) ⟨52808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum392 (mem264 Elkies28.K28Z005.datum392 hm1) ⟨52809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum393 (mem264 Elkies28.K28Z005.datum393 hm2) ⟨52810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142458

namespace Row142459
local instance : Fact (Nat.Prime 651811) := ⟨Elkies28.K28Z005.datum394.prime⟩
noncomputable def split : SplitData 651811 where
  t0 := Elkies28.K28Z005.datum394.translatedRoot
  t1 := Elkies28.K28Z005.datum395.translatedRoot
  t2 := Elkies28.K28Z005.datum396.translatedRoot
  exponent := Elkies28.K28Z005.datum394.exponent
  root0 := Elkies28.K28Z005.datum394.root
  root1 := Elkies28.K28Z005.datum395.root
  root2 := Elkies28.K28Z005.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52811, by decide⟩ ⟨52812, by decide⟩ ⟨52813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142459) = [(52811, 2), (52812, 2), (52813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum394 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum395 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum396 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum394 (mem264 Elkies28.K28Z005.datum394 hm0) ⟨52811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum395 (mem264 Elkies28.K28Z005.datum395 hm1) ⟨52812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum396 (mem264 Elkies28.K28Z005.datum396 hm2) ⟨52813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142459

namespace Row142460
local instance : Fact (Nat.Prime 651863) := ⟨Elkies28.K28Z005.datum402.prime⟩
noncomputable def split : SplitData 651863 where
  t0 := Elkies28.K28Z005.datum402.translatedRoot
  t1 := Elkies28.K28Z005.datum403.translatedRoot
  t2 := Elkies28.K28Z005.datum404.translatedRoot
  exponent := Elkies28.K28Z005.datum402.exponent
  root0 := Elkies28.K28Z005.datum402.root
  root1 := Elkies28.K28Z005.datum403.root
  root2 := Elkies28.K28Z005.datum404.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52819, by decide⟩ ⟨52820, by decide⟩ ⟨52821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142460) = [(52819, 2), (52820, 2), (52821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum402 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum403 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum404 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum402 (mem264 Elkies28.K28Z005.datum402 hm0) ⟨52819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum403 (mem264 Elkies28.K28Z005.datum403 hm1) ⟨52820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum404 (mem264 Elkies28.K28Z005.datum404 hm2) ⟨52821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142460

namespace Row142461
local instance : Fact (Nat.Prime 651877) := ⟨Elkies28.K28Z005.datum406.prime⟩
noncomputable def split : SplitData 651877 where
  t0 := Elkies28.K28Z005.datum406.translatedRoot
  t1 := Elkies28.K28Z005.datum407.translatedRoot
  t2 := Elkies28.K28Z005.datum408.translatedRoot
  exponent := Elkies28.K28Z005.datum406.exponent
  root0 := Elkies28.K28Z005.datum406.root
  root1 := Elkies28.K28Z005.datum407.root
  root2 := Elkies28.K28Z005.datum408.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52823, by decide⟩ ⟨52824, by decide⟩ ⟨52825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142461) = [(52823, 2), (52824, 2), (52825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum406 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum407 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum408 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum406 (mem264 Elkies28.K28Z005.datum406 hm0) ⟨52823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum407 (mem264 Elkies28.K28Z005.datum407 hm1) ⟨52824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum408 (mem264 Elkies28.K28Z005.datum408 hm2) ⟨52825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142461

namespace Row142462
local instance : Fact (Nat.Prime 652081) := ⟨Elkies28.K28Z005.datum414.prime⟩
noncomputable def split : SplitData 652081 where
  t0 := Elkies28.K28Z005.datum414.translatedRoot
  t1 := Elkies28.K28Z005.datum415.translatedRoot
  t2 := Elkies28.K28Z005.datum416.translatedRoot
  exponent := Elkies28.K28Z005.datum414.exponent
  root0 := Elkies28.K28Z005.datum414.root
  root1 := Elkies28.K28Z005.datum415.root
  root2 := Elkies28.K28Z005.datum416.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52831, by decide⟩ ⟨52832, by decide⟩ ⟨52833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142462) = [(52831, 2), (52832, 2), (52833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum414 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum415 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum416 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum414 (mem264 Elkies28.K28Z005.datum414 hm0) ⟨52831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum415 (mem264 Elkies28.K28Z005.datum415 hm1) ⟨52832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum416 (mem264 Elkies28.K28Z005.datum416 hm2) ⟨52833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142462

namespace Row142463
local instance : Fact (Nat.Prime 652241) := ⟨Elkies28.K28Z005.datum422.prime⟩
noncomputable def split : SplitData 652241 where
  t0 := Elkies28.K28Z005.datum422.translatedRoot
  t1 := Elkies28.K28Z005.datum423.translatedRoot
  t2 := Elkies28.K28Z005.datum424.translatedRoot
  exponent := Elkies28.K28Z005.datum422.exponent
  root0 := Elkies28.K28Z005.datum422.root
  root1 := Elkies28.K28Z005.datum423.root
  root2 := Elkies28.K28Z005.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52839, by decide⟩ ⟨52840, by decide⟩ ⟨52841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142463) = [(52839, 2), (52840, 2), (52841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum422 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum423 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum424 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum422 (mem264 Elkies28.K28Z005.datum422 hm0) ⟨52839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum423 (mem264 Elkies28.K28Z005.datum423 hm1) ⟨52840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum424 (mem264 Elkies28.K28Z005.datum424 hm2) ⟨52841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142463

namespace Row142464
local instance : Fact (Nat.Prime 652357) := ⟨Elkies28.K28Z005.datum430.prime⟩
noncomputable def split : SplitData 652357 where
  t0 := Elkies28.K28Z005.datum430.translatedRoot
  t1 := Elkies28.K28Z005.datum431.translatedRoot
  t2 := Elkies28.K28Z005.datum432.translatedRoot
  exponent := Elkies28.K28Z005.datum430.exponent
  root0 := Elkies28.K28Z005.datum430.root
  root1 := Elkies28.K28Z005.datum431.root
  root2 := Elkies28.K28Z005.datum432.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52847, by decide⟩ ⟨52848, by decide⟩ ⟨52849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142464) = [(52847, 2), (52848, 2), (52849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum430 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum431 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum432 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum430 (mem264 Elkies28.K28Z005.datum430 hm0) ⟨52847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum431 (mem264 Elkies28.K28Z005.datum431 hm1) ⟨52848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum432 (mem264 Elkies28.K28Z005.datum432 hm2) ⟨52849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142464

namespace Row142465
local instance : Fact (Nat.Prime 652541) := ⟨Elkies28.K28Z005.datum441.prime⟩
noncomputable def split : SplitData 652541 where
  t0 := Elkies28.K28Z005.datum441.translatedRoot
  t1 := Elkies28.K28Z005.datum442.translatedRoot
  t2 := Elkies28.K28Z005.datum443.translatedRoot
  exponent := Elkies28.K28Z005.datum441.exponent
  root0 := Elkies28.K28Z005.datum441.root
  root1 := Elkies28.K28Z005.datum442.root
  root2 := Elkies28.K28Z005.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52858, by decide⟩ ⟨52859, by decide⟩ ⟨52860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142465) = [(52858, 2), (52859, 2), (52860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum441 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum442 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum443 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum441 (mem264 Elkies28.K28Z005.datum441 hm0) ⟨52858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum442 (mem264 Elkies28.K28Z005.datum442 hm1) ⟨52859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum443 (mem264 Elkies28.K28Z005.datum443 hm2) ⟨52860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142465

namespace Row142466
local instance : Fact (Nat.Prime 652543) := ⟨Elkies28.K28Z005.datum444.prime⟩
noncomputable def split : SplitData 652543 where
  t0 := Elkies28.K28Z005.datum444.translatedRoot
  t1 := Elkies28.K28Z005.datum445.translatedRoot
  t2 := Elkies28.K28Z005.datum446.translatedRoot
  exponent := Elkies28.K28Z005.datum444.exponent
  root0 := Elkies28.K28Z005.datum444.root
  root1 := Elkies28.K28Z005.datum445.root
  root2 := Elkies28.K28Z005.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52861, by decide⟩ ⟨52862, by decide⟩ ⟨52863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142466) = [(52861, 2), (52862, 2), (52863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum444 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum445 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum446 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum444 (mem264 Elkies28.K28Z005.datum444 hm0) ⟨52861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum445 (mem264 Elkies28.K28Z005.datum445 hm1) ⟨52862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum446 (mem264 Elkies28.K28Z005.datum446 hm2) ⟨52863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142466

namespace Row142467
local instance : Fact (Nat.Prime 652573) := ⟨Elkies28.K28Z005.datum449.prime⟩
noncomputable def split : SplitData 652573 where
  t0 := Elkies28.K28Z005.datum449.translatedRoot
  t1 := Elkies28.K28Z005.datum450.translatedRoot
  t2 := Elkies28.K28Z005.datum451.translatedRoot
  exponent := Elkies28.K28Z005.datum449.exponent
  root0 := Elkies28.K28Z005.datum449.root
  root1 := Elkies28.K28Z005.datum450.root
  root2 := Elkies28.K28Z005.datum451.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52866, by decide⟩ ⟨52867, by decide⟩ ⟨52868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142467) = [(52866, 2), (52867, 2), (52868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum449 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum450 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum451 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum449 (mem264 Elkies28.K28Z005.datum449 hm0) ⟨52866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum450 (mem264 Elkies28.K28Z005.datum450 hm1) ⟨52867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum451 (mem264 Elkies28.K28Z005.datum451 hm2) ⟨52868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142467

namespace Row142468
local instance : Fact (Nat.Prime 652591) := ⟨Elkies28.K28Z005.datum453.prime⟩
noncomputable def split : SplitData 652591 where
  t0 := Elkies28.K28Z005.datum453.translatedRoot
  t1 := Elkies28.K28Z005.datum454.translatedRoot
  t2 := Elkies28.K28Z005.datum455.translatedRoot
  exponent := Elkies28.K28Z005.datum453.exponent
  root0 := Elkies28.K28Z005.datum453.root
  root1 := Elkies28.K28Z005.datum454.root
  root2 := Elkies28.K28Z005.datum455.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52870, by decide⟩ ⟨52871, by decide⟩ ⟨52872, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142468) = [(52870, 2), (52871, 2), (52872, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum453 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum454 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum455 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum453 (mem264 Elkies28.K28Z005.datum453 hm0) ⟨52870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum454 (mem264 Elkies28.K28Z005.datum454 hm1) ⟨52871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum455 (mem264 Elkies28.K28Z005.datum455 hm2) ⟨52872, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142468

namespace Row142469
local instance : Fact (Nat.Prime 652621) := ⟨Elkies28.K28Z005.datum458.prime⟩
noncomputable def split : SplitData 652621 where
  t0 := Elkies28.K28Z005.datum458.translatedRoot
  t1 := Elkies28.K28Z005.datum459.translatedRoot
  t2 := Elkies28.K28Z005.datum460.translatedRoot
  exponent := Elkies28.K28Z005.datum458.exponent
  root0 := Elkies28.K28Z005.datum458.root
  root1 := Elkies28.K28Z005.datum459.root
  root2 := Elkies28.K28Z005.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52875, by decide⟩ ⟨52876, by decide⟩ ⟨52877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142469) = [(52875, 2), (52876, 2), (52877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum458 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum459 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum460 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum458 (mem264 Elkies28.K28Z005.datum458 hm0) ⟨52875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum459 (mem264 Elkies28.K28Z005.datum459 hm1) ⟨52876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum460 (mem264 Elkies28.K28Z005.datum460 hm2) ⟨52877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142469

namespace Row142470
local instance : Fact (Nat.Prime 652657) := ⟨Elkies28.K28Z005.datum463.prime⟩
noncomputable def split : SplitData 652657 where
  t0 := Elkies28.K28Z005.datum463.translatedRoot
  t1 := Elkies28.K28Z005.datum464.translatedRoot
  t2 := Elkies28.K28Z005.datum465.translatedRoot
  exponent := Elkies28.K28Z005.datum463.exponent
  root0 := Elkies28.K28Z005.datum463.root
  root1 := Elkies28.K28Z005.datum464.root
  root2 := Elkies28.K28Z005.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52880, by decide⟩ ⟨52881, by decide⟩ ⟨52882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142470) = [(52880, 2), (52881, 2), (52882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum463 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum464 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum465 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum463 (mem264 Elkies28.K28Z005.datum463 hm0) ⟨52880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum464 (mem264 Elkies28.K28Z005.datum464 hm1) ⟨52881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum465 (mem264 Elkies28.K28Z005.datum465 hm2) ⟨52882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142470

namespace Row142471
local instance : Fact (Nat.Prime 652723) := ⟨Elkies28.K28Z005.datum467.prime⟩
noncomputable def split : SplitData 652723 where
  t0 := Elkies28.K28Z005.datum467.translatedRoot
  t1 := Elkies28.K28Z005.datum468.translatedRoot
  t2 := Elkies28.K28Z005.datum469.translatedRoot
  exponent := Elkies28.K28Z005.datum467.exponent
  root0 := Elkies28.K28Z005.datum467.root
  root1 := Elkies28.K28Z005.datum468.root
  root2 := Elkies28.K28Z005.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52884, by decide⟩ ⟨52885, by decide⟩ ⟨52886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142471) = [(52884, 2), (52885, 2), (52886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum467 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum468 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum469 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum467 (mem264 Elkies28.K28Z005.datum467 hm0) ⟨52884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum468 (mem264 Elkies28.K28Z005.datum468 hm1) ⟨52885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum469 (mem264 Elkies28.K28Z005.datum469 hm2) ⟨52886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142471

namespace Row142472
local instance : Fact (Nat.Prime 652741) := ⟨Elkies28.K28Z005.datum473.prime⟩
noncomputable def split : SplitData 652741 where
  t0 := Elkies28.K28Z005.datum473.translatedRoot
  t1 := Elkies28.K28Z005.datum474.translatedRoot
  t2 := Elkies28.K28Z005.datum475.translatedRoot
  exponent := Elkies28.K28Z005.datum473.exponent
  root0 := Elkies28.K28Z005.datum473.root
  root1 := Elkies28.K28Z005.datum474.root
  root2 := Elkies28.K28Z005.datum475.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52890, by decide⟩ ⟨52891, by decide⟩ ⟨52892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142472) = [(52890, 2), (52891, 2), (52892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum473 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum474 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum475 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum473 (mem264 Elkies28.K28Z005.datum473 hm0) ⟨52890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum474 (mem264 Elkies28.K28Z005.datum474 hm1) ⟨52891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum475 (mem264 Elkies28.K28Z005.datum475 hm2) ⟨52892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142472

namespace Row142473
local instance : Fact (Nat.Prime 652787) := ⟨Elkies28.K28Z005.datum478.prime⟩
noncomputable def split : SplitData 652787 where
  t0 := Elkies28.K28Z005.datum478.translatedRoot
  t1 := Elkies28.K28Z005.datum479.translatedRoot
  t2 := Elkies28.K28Z005.datum480.translatedRoot
  exponent := Elkies28.K28Z005.datum478.exponent
  root0 := Elkies28.K28Z005.datum478.root
  root1 := Elkies28.K28Z005.datum479.root
  root2 := Elkies28.K28Z005.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52895, by decide⟩ ⟨52896, by decide⟩ ⟨52897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142473) = [(52895, 2), (52896, 2), (52897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum478 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum479 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum480 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum478 (mem264 Elkies28.K28Z005.datum478 hm0) ⟨52895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum479 (mem264 Elkies28.K28Z005.datum479 hm1) ⟨52896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum480 (mem264 Elkies28.K28Z005.datum480 hm2) ⟨52897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142473

namespace Row142474
local instance : Fact (Nat.Prime 652811) := ⟨Elkies28.K28Z005.datum481.prime⟩
noncomputable def split : SplitData 652811 where
  t0 := Elkies28.K28Z005.datum481.translatedRoot
  t1 := Elkies28.K28Z005.datum482.translatedRoot
  t2 := Elkies28.K28Z005.datum483.translatedRoot
  exponent := Elkies28.K28Z005.datum481.exponent
  root0 := Elkies28.K28Z005.datum481.root
  root1 := Elkies28.K28Z005.datum482.root
  root2 := Elkies28.K28Z005.datum483.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52898, by decide⟩ ⟨52899, by decide⟩ ⟨52900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142474) = [(52898, 2), (52899, 2), (52900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum481 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum482 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum483 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum481 (mem264 Elkies28.K28Z005.datum481 hm0) ⟨52898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum482 (mem264 Elkies28.K28Z005.datum482 hm1) ⟨52899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum483 (mem264 Elkies28.K28Z005.datum483 hm2) ⟨52900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142474

namespace Row142475
local instance : Fact (Nat.Prime 652831) := ⟨Elkies28.K28Z005.datum484.prime⟩
noncomputable def split : SplitData 652831 where
  t0 := Elkies28.K28Z005.datum484.translatedRoot
  t1 := Elkies28.K28Z005.datum485.translatedRoot
  t2 := Elkies28.K28Z005.datum486.translatedRoot
  exponent := Elkies28.K28Z005.datum484.exponent
  root0 := Elkies28.K28Z005.datum484.root
  root1 := Elkies28.K28Z005.datum485.root
  root2 := Elkies28.K28Z005.datum486.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52901, by decide⟩ ⟨52902, by decide⟩ ⟨52903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142475) = [(52901, 2), (52902, 2), (52903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum484 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum485 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum486 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum484 (mem264 Elkies28.K28Z005.datum484 hm0) ⟨52901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum485 (mem264 Elkies28.K28Z005.datum485 hm1) ⟨52902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum486 (mem264 Elkies28.K28Z005.datum486 hm2) ⟨52903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142475

namespace Row142476
local instance : Fact (Nat.Prime 652837) := ⟨Elkies28.K28Z005.datum487.prime⟩
noncomputable def split : SplitData 652837 where
  t0 := Elkies28.K28Z005.datum487.translatedRoot
  t1 := Elkies28.K28Z005.datum488.translatedRoot
  t2 := Elkies28.K28Z005.datum489.translatedRoot
  exponent := Elkies28.K28Z005.datum487.exponent
  root0 := Elkies28.K28Z005.datum487.root
  root1 := Elkies28.K28Z005.datum488.root
  root2 := Elkies28.K28Z005.datum489.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52904, by decide⟩ ⟨52905, by decide⟩ ⟨52906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142476) = [(52904, 2), (52905, 2), (52906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum487 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum488 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum489 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum487 (mem264 Elkies28.K28Z005.datum487 hm0) ⟨52904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum488 (mem264 Elkies28.K28Z005.datum488 hm1) ⟨52905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum489 (mem264 Elkies28.K28Z005.datum489 hm2) ⟨52906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142476

namespace Row142477
local instance : Fact (Nat.Prime 652849) := ⟨Elkies28.K28Z005.datum490.prime⟩
noncomputable def split : SplitData 652849 where
  t0 := Elkies28.K28Z005.datum490.translatedRoot
  t1 := Elkies28.K28Z005.datum491.translatedRoot
  t2 := Elkies28.K28Z005.datum492.translatedRoot
  exponent := Elkies28.K28Z005.datum490.exponent
  root0 := Elkies28.K28Z005.datum490.root
  root1 := Elkies28.K28Z005.datum491.root
  root2 := Elkies28.K28Z005.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52907, by decide⟩ ⟨52908, by decide⟩ ⟨52909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142477) = [(52907, 2), (52908, 2), (52909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum490 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum491 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum492 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum490 (mem264 Elkies28.K28Z005.datum490 hm0) ⟨52907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum491 (mem264 Elkies28.K28Z005.datum491 hm1) ⟨52908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum492 (mem264 Elkies28.K28Z005.datum492 hm2) ⟨52909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142477

namespace Row142478
local instance : Fact (Nat.Prime 652853) := ⟨Elkies28.K28Z005.datum493.prime⟩
noncomputable def split : SplitData 652853 where
  t0 := Elkies28.K28Z005.datum493.translatedRoot
  t1 := Elkies28.K28Z005.datum494.translatedRoot
  t2 := Elkies28.K28Z005.datum495.translatedRoot
  exponent := Elkies28.K28Z005.datum493.exponent
  root0 := Elkies28.K28Z005.datum493.root
  root1 := Elkies28.K28Z005.datum494.root
  root2 := Elkies28.K28Z005.datum495.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52910, by decide⟩ ⟨52911, by decide⟩ ⟨52912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142478) = [(52910, 2), (52911, 2), (52912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum493 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum494 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum495 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum493 (mem264 Elkies28.K28Z005.datum493 hm0) ⟨52910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum494 (mem264 Elkies28.K28Z005.datum494 hm1) ⟨52911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum495 (mem264 Elkies28.K28Z005.datum495 hm2) ⟨52912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142478

namespace Row142479
local instance : Fact (Nat.Prime 652913) := ⟨Elkies28.K28Z005.datum499.prime⟩
noncomputable def split : SplitData 652913 where
  t0 := Elkies28.K28Z005.datum499.translatedRoot
  t1 := Elkies28.K28Z005.datum500.translatedRoot
  t2 := Elkies28.K28Z005.datum501.translatedRoot
  exponent := Elkies28.K28Z005.datum499.exponent
  root0 := Elkies28.K28Z005.datum499.root
  root1 := Elkies28.K28Z005.datum500.root
  root2 := Elkies28.K28Z005.datum501.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52916, by decide⟩ ⟨52917, by decide⟩ ⟨52918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142479) = [(52916, 2), (52917, 2), (52918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum499 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum500 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum501 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum499 (mem264 Elkies28.K28Z005.datum499 hm0) ⟨52916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum500 (mem264 Elkies28.K28Z005.datum500 hm1) ⟨52917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum501 (mem264 Elkies28.K28Z005.datum501 hm2) ⟨52918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142479

namespace Row142480
local instance : Fact (Nat.Prime 652957) := ⟨Elkies28.K28Z005.datum505.prime⟩
noncomputable def split : SplitData 652957 where
  t0 := Elkies28.K28Z005.datum505.translatedRoot
  t1 := Elkies28.K28Z005.datum506.translatedRoot
  t2 := Elkies28.K28Z005.datum507.translatedRoot
  exponent := Elkies28.K28Z005.datum505.exponent
  root0 := Elkies28.K28Z005.datum505.root
  root1 := Elkies28.K28Z005.datum506.root
  root2 := Elkies28.K28Z005.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52922, by decide⟩ ⟨52923, by decide⟩ ⟨52924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142480) = [(52922, 2), (52923, 2), (52924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum505 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum506 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum507 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum505 (mem264 Elkies28.K28Z005.datum505 hm0) ⟨52922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum506 (mem264 Elkies28.K28Z005.datum506 hm1) ⟨52923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum507 (mem264 Elkies28.K28Z005.datum507 hm2) ⟨52924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142480

namespace Row142481
local instance : Fact (Nat.Prime 653281) := ⟨Elkies28.K28Z005.datum519.prime⟩
noncomputable def split : SplitData 653281 where
  t0 := Elkies28.K28Z005.datum519.translatedRoot
  t1 := Elkies28.K28Z005.datum520.translatedRoot
  t2 := Elkies28.K28Z005.datum521.translatedRoot
  exponent := Elkies28.K28Z005.datum519.exponent
  root0 := Elkies28.K28Z005.datum519.root
  root1 := Elkies28.K28Z005.datum520.root
  root2 := Elkies28.K28Z005.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52936, by decide⟩ ⟨52937, by decide⟩ ⟨52938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142481) = [(52936, 2), (52937, 2), (52938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum519 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum520 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum521 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum519 (mem264 Elkies28.K28Z005.datum519 hm0) ⟨52936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum520 (mem264 Elkies28.K28Z005.datum520 hm1) ⟨52937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum521 (mem264 Elkies28.K28Z005.datum521 hm2) ⟨52938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142481

namespace Row142482
local instance : Fact (Nat.Prime 653357) := ⟨Elkies28.K28Z005.datum523.prime⟩
noncomputable def split : SplitData 653357 where
  t0 := Elkies28.K28Z005.datum523.translatedRoot
  t1 := Elkies28.K28Z005.datum524.translatedRoot
  t2 := Elkies28.K28Z005.datum525.translatedRoot
  exponent := Elkies28.K28Z005.datum523.exponent
  root0 := Elkies28.K28Z005.datum523.root
  root1 := Elkies28.K28Z005.datum524.root
  root2 := Elkies28.K28Z005.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52940, by decide⟩ ⟨52941, by decide⟩ ⟨52942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142482) = [(52940, 2), (52941, 2), (52942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum523 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum524 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum525 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum523 (mem264 Elkies28.K28Z005.datum523 hm0) ⟨52940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum524 (mem264 Elkies28.K28Z005.datum524 hm1) ⟨52941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum525 (mem264 Elkies28.K28Z005.datum525 hm2) ⟨52942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142482

namespace Row142483
local instance : Fact (Nat.Prime 653507) := ⟨Elkies28.K28Z005.datum531.prime⟩
noncomputable def split : SplitData 653507 where
  t0 := Elkies28.K28Z005.datum531.translatedRoot
  t1 := Elkies28.K28Z005.datum532.translatedRoot
  t2 := Elkies28.K28Z005.datum533.translatedRoot
  exponent := Elkies28.K28Z005.datum531.exponent
  root0 := Elkies28.K28Z005.datum531.root
  root1 := Elkies28.K28Z005.datum532.root
  root2 := Elkies28.K28Z005.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52948, by decide⟩ ⟨52949, by decide⟩ ⟨52950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142483) = [(52948, 2), (52949, 2), (52950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum531 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum532 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum533 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum531 (mem264 Elkies28.K28Z005.datum531 hm0) ⟨52948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum532 (mem264 Elkies28.K28Z005.datum532 hm1) ⟨52949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum533 (mem264 Elkies28.K28Z005.datum533 hm2) ⟨52950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142483

namespace Row142484
local instance : Fact (Nat.Prime 653539) := ⟨Elkies28.K28Z005.datum536.prime⟩
noncomputable def split : SplitData 653539 where
  t0 := Elkies28.K28Z005.datum536.translatedRoot
  t1 := Elkies28.K28Z005.datum537.translatedRoot
  t2 := Elkies28.K28Z005.datum538.translatedRoot
  exponent := Elkies28.K28Z005.datum536.exponent
  root0 := Elkies28.K28Z005.datum536.root
  root1 := Elkies28.K28Z005.datum537.root
  root2 := Elkies28.K28Z005.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52953, by decide⟩ ⟨52954, by decide⟩ ⟨52955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142484) = [(52953, 2), (52954, 2), (52955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum536 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum537 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum538 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum536 (mem264 Elkies28.K28Z005.datum536 hm0) ⟨52953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum537 (mem264 Elkies28.K28Z005.datum537 hm1) ⟨52954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum538 (mem264 Elkies28.K28Z005.datum538 hm2) ⟨52955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142484

namespace Row142485
local instance : Fact (Nat.Prime 653687) := ⟨Elkies28.K28Z005.datum545.prime⟩
noncomputable def split : SplitData 653687 where
  t0 := Elkies28.K28Z005.datum545.translatedRoot
  t1 := Elkies28.K28Z005.datum546.translatedRoot
  t2 := Elkies28.K28Z005.datum547.translatedRoot
  exponent := Elkies28.K28Z005.datum545.exponent
  root0 := Elkies28.K28Z005.datum545.root
  root1 := Elkies28.K28Z005.datum546.root
  root2 := Elkies28.K28Z005.datum547.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52962, by decide⟩ ⟨52963, by decide⟩ ⟨52964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142485) = [(52962, 2), (52963, 2), (52964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum545 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum546 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum547 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum545 (mem264 Elkies28.K28Z005.datum545 hm0) ⟨52962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum546 (mem264 Elkies28.K28Z005.datum546 hm1) ⟨52963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum547 (mem264 Elkies28.K28Z005.datum547 hm2) ⟨52964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142485

namespace Row142486
local instance : Fact (Nat.Prime 653761) := ⟨Elkies28.K28Z005.datum550.prime⟩
noncomputable def split : SplitData 653761 where
  t0 := Elkies28.K28Z005.datum550.translatedRoot
  t1 := Elkies28.K28Z005.datum551.translatedRoot
  t2 := Elkies28.K28Z005.datum552.translatedRoot
  exponent := Elkies28.K28Z005.datum550.exponent
  root0 := Elkies28.K28Z005.datum550.root
  root1 := Elkies28.K28Z005.datum551.root
  root2 := Elkies28.K28Z005.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52967, by decide⟩ ⟨52968, by decide⟩ ⟨52969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142486) = [(52967, 2), (52968, 2), (52969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum550 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum551 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum552 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum550 (mem264 Elkies28.K28Z005.datum550 hm0) ⟨52967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum551 (mem264 Elkies28.K28Z005.datum551 hm1) ⟨52968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum552 (mem264 Elkies28.K28Z005.datum552 hm2) ⟨52969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142486

namespace Row142487
local instance : Fact (Nat.Prime 653789) := ⟨Elkies28.K28Z005.datum554.prime⟩
noncomputable def split : SplitData 653789 where
  t0 := Elkies28.K28Z005.datum554.translatedRoot
  t1 := Elkies28.K28Z005.datum555.translatedRoot
  t2 := Elkies28.K28Z005.datum556.translatedRoot
  exponent := Elkies28.K28Z005.datum554.exponent
  root0 := Elkies28.K28Z005.datum554.root
  root1 := Elkies28.K28Z005.datum555.root
  root2 := Elkies28.K28Z005.datum556.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52971, by decide⟩ ⟨52972, by decide⟩ ⟨52973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142487) = [(52971, 2), (52972, 2), (52973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum554 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum555 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum556 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum554 (mem264 Elkies28.K28Z005.datum554 hm0) ⟨52971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum555 (mem264 Elkies28.K28Z005.datum555 hm1) ⟨52972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum556 (mem264 Elkies28.K28Z005.datum556 hm2) ⟨52973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142487

namespace Row142488
local instance : Fact (Nat.Prime 653903) := ⟨Elkies28.K28Z005.datum563.prime⟩
noncomputable def split : SplitData 653903 where
  t0 := Elkies28.K28Z005.datum563.translatedRoot
  t1 := Elkies28.K28Z005.datum564.translatedRoot
  t2 := Elkies28.K28Z005.datum565.translatedRoot
  exponent := Elkies28.K28Z005.datum563.exponent
  root0 := Elkies28.K28Z005.datum563.root
  root1 := Elkies28.K28Z005.datum564.root
  root2 := Elkies28.K28Z005.datum565.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52980, by decide⟩ ⟨52981, by decide⟩ ⟨52982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142488) = [(52980, 2), (52981, 2), (52982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum563 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum564 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum565 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum563 (mem264 Elkies28.K28Z005.datum563 hm0) ⟨52980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum564 (mem264 Elkies28.K28Z005.datum564 hm1) ⟨52981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum565 (mem264 Elkies28.K28Z005.datum565 hm2) ⟨52982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142488

namespace Row142489
local instance : Fact (Nat.Prime 653951) := ⟨Elkies28.K28Z005.datum569.prime⟩
noncomputable def split : SplitData 653951 where
  t0 := Elkies28.K28Z005.datum569.translatedRoot
  t1 := Elkies28.K28Z005.datum570.translatedRoot
  t2 := Elkies28.K28Z005.datum571.translatedRoot
  exponent := Elkies28.K28Z005.datum569.exponent
  root0 := Elkies28.K28Z005.datum569.root
  root1 := Elkies28.K28Z005.datum570.root
  root2 := Elkies28.K28Z005.datum571.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52986, by decide⟩ ⟨52987, by decide⟩ ⟨52988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142489) = [(52986, 2), (52987, 2), (52988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum569 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum570 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum571 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum569 (mem264 Elkies28.K28Z005.datum569 hm0) ⟨52986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum570 (mem264 Elkies28.K28Z005.datum570 hm1) ⟨52987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum571 (mem264 Elkies28.K28Z005.datum571 hm2) ⟨52988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142489

namespace Row142490
local instance : Fact (Nat.Prime 653993) := ⟨Elkies28.K28Z005.datum575.prime⟩
noncomputable def split : SplitData 653993 where
  t0 := Elkies28.K28Z005.datum575.translatedRoot
  t1 := Elkies28.K28Z005.datum576.translatedRoot
  t2 := Elkies28.K28Z005.datum577.translatedRoot
  exponent := Elkies28.K28Z005.datum575.exponent
  root0 := Elkies28.K28Z005.datum575.root
  root1 := Elkies28.K28Z005.datum576.root
  root2 := Elkies28.K28Z005.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52992, by decide⟩ ⟨52993, by decide⟩ ⟨52994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142490) = [(52992, 2), (52993, 2), (52994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum575 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum576 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum577 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum575 (mem264 Elkies28.K28Z005.datum575 hm0) ⟨52992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum576 (mem264 Elkies28.K28Z005.datum576 hm1) ⟨52993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum577 (mem264 Elkies28.K28Z005.datum577 hm2) ⟨52994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142490

namespace Row142491
local instance : Fact (Nat.Prime 654047) := ⟨Elkies28.K28Z005.datum581.prime⟩
noncomputable def split : SplitData 654047 where
  t0 := Elkies28.K28Z005.datum581.translatedRoot
  t1 := Elkies28.K28Z005.datum582.translatedRoot
  t2 := Elkies28.K28Z005.datum583.translatedRoot
  exponent := Elkies28.K28Z005.datum581.exponent
  root0 := Elkies28.K28Z005.datum581.root
  root1 := Elkies28.K28Z005.datum582.root
  root2 := Elkies28.K28Z005.datum583.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨52998, by decide⟩ ⟨52999, by decide⟩ ⟨53000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142491) = [(52998, 2), (52999, 2), (53000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum581 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum582 ∈ Elkies28.K28C264.rawData := by simp [Elkies28.K28C264.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum583 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum581 (mem264 Elkies28.K28Z005.datum581 hm0) ⟨52998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum582 (mem264 Elkies28.K28Z005.datum582 hm1) ⟨52999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum583 (mem265 Elkies28.K28Z005.datum583 hm2) ⟨53000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142491

namespace Row142492
local instance : Fact (Nat.Prime 654163) := ⟨Elkies28.K28Z005.datum589.prime⟩
noncomputable def split : SplitData 654163 where
  t0 := Elkies28.K28Z005.datum589.translatedRoot
  t1 := Elkies28.K28Z005.datum590.translatedRoot
  t2 := Elkies28.K28Z005.datum591.translatedRoot
  exponent := Elkies28.K28Z005.datum589.exponent
  root0 := Elkies28.K28Z005.datum589.root
  root1 := Elkies28.K28Z005.datum590.root
  root2 := Elkies28.K28Z005.datum591.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53006, by decide⟩ ⟨53007, by decide⟩ ⟨53008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142492) = [(53006, 2), (53007, 2), (53008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum589 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum590 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum591 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum589 (mem265 Elkies28.K28Z005.datum589 hm0) ⟨53006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum590 (mem265 Elkies28.K28Z005.datum590 hm1) ⟨53007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum591 (mem265 Elkies28.K28Z005.datum591 hm2) ⟨53008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142492

namespace Row142493
local instance : Fact (Nat.Prime 654301) := ⟨Elkies28.K28Z005.datum602.prime⟩
noncomputable def split : SplitData 654301 where
  t0 := Elkies28.K28Z005.datum602.translatedRoot
  t1 := Elkies28.K28Z005.datum603.translatedRoot
  t2 := Elkies28.K28Z005.datum604.translatedRoot
  exponent := Elkies28.K28Z005.datum602.exponent
  root0 := Elkies28.K28Z005.datum602.root
  root1 := Elkies28.K28Z005.datum603.root
  root2 := Elkies28.K28Z005.datum604.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53019, by decide⟩ ⟨53020, by decide⟩ ⟨53021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142493) = [(53019, 2), (53020, 2), (53021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum602 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum603 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum604 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum602 (mem265 Elkies28.K28Z005.datum602 hm0) ⟨53019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum603 (mem265 Elkies28.K28Z005.datum603 hm1) ⟨53020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum604 (mem265 Elkies28.K28Z005.datum604 hm2) ⟨53021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142493

namespace Row142494
local instance : Fact (Nat.Prime 654307) := ⟨Elkies28.K28Z005.datum605.prime⟩
noncomputable def split : SplitData 654307 where
  t0 := Elkies28.K28Z005.datum605.translatedRoot
  t1 := Elkies28.K28Z005.datum606.translatedRoot
  t2 := Elkies28.K28Z005.datum607.translatedRoot
  exponent := Elkies28.K28Z005.datum605.exponent
  root0 := Elkies28.K28Z005.datum605.root
  root1 := Elkies28.K28Z005.datum606.root
  root2 := Elkies28.K28Z005.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53022, by decide⟩ ⟨53023, by decide⟩ ⟨53024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142494) = [(53022, 2), (53023, 2), (53024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum605 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum606 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum607 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum605 (mem265 Elkies28.K28Z005.datum605 hm0) ⟨53022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum606 (mem265 Elkies28.K28Z005.datum606 hm1) ⟨53023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum607 (mem265 Elkies28.K28Z005.datum607 hm2) ⟨53024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142494

namespace Row142495
local instance : Fact (Nat.Prime 654371) := ⟨Elkies28.K28Z005.datum610.prime⟩
noncomputable def split : SplitData 654371 where
  t0 := Elkies28.K28Z005.datum610.translatedRoot
  t1 := Elkies28.K28Z005.datum611.translatedRoot
  t2 := Elkies28.K28Z005.datum612.translatedRoot
  exponent := Elkies28.K28Z005.datum610.exponent
  root0 := Elkies28.K28Z005.datum610.root
  root1 := Elkies28.K28Z005.datum611.root
  root2 := Elkies28.K28Z005.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53027, by decide⟩ ⟨53028, by decide⟩ ⟨53029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142495) = [(53027, 2), (53028, 2), (53029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum610 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum611 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum612 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum610 (mem265 Elkies28.K28Z005.datum610 hm0) ⟨53027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum611 (mem265 Elkies28.K28Z005.datum611 hm1) ⟨53028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum612 (mem265 Elkies28.K28Z005.datum612 hm2) ⟨53029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142495

namespace Row142496
local instance : Fact (Nat.Prime 654509) := ⟨Elkies28.K28Z005.datum616.prime⟩
noncomputable def split : SplitData 654509 where
  t0 := Elkies28.K28Z005.datum616.translatedRoot
  t1 := Elkies28.K28Z005.datum617.translatedRoot
  t2 := Elkies28.K28Z005.datum618.translatedRoot
  exponent := Elkies28.K28Z005.datum616.exponent
  root0 := Elkies28.K28Z005.datum616.root
  root1 := Elkies28.K28Z005.datum617.root
  root2 := Elkies28.K28Z005.datum618.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53033, by decide⟩ ⟨53034, by decide⟩ ⟨53035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142496) = [(53033, 2), (53034, 2), (53035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum616 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum617 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum618 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum616 (mem265 Elkies28.K28Z005.datum616 hm0) ⟨53033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum617 (mem265 Elkies28.K28Z005.datum617 hm1) ⟨53034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum618 (mem265 Elkies28.K28Z005.datum618 hm2) ⟨53035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142496

namespace Row142497
local instance : Fact (Nat.Prime 654553) := ⟨Elkies28.K28Z005.datum620.prime⟩
noncomputable def split : SplitData 654553 where
  t0 := Elkies28.K28Z005.datum620.translatedRoot
  t1 := Elkies28.K28Z005.datum621.translatedRoot
  t2 := Elkies28.K28Z005.datum622.translatedRoot
  exponent := Elkies28.K28Z005.datum620.exponent
  root0 := Elkies28.K28Z005.datum620.root
  root1 := Elkies28.K28Z005.datum621.root
  root2 := Elkies28.K28Z005.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53037, by decide⟩ ⟨53038, by decide⟩ ⟨53039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142497) = [(53037, 2), (53038, 2), (53039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum620 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum621 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum622 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum620 (mem265 Elkies28.K28Z005.datum620 hm0) ⟨53037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum621 (mem265 Elkies28.K28Z005.datum621 hm1) ⟨53038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum622 (mem265 Elkies28.K28Z005.datum622 hm2) ⟨53039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142497

namespace Row142498
local instance : Fact (Nat.Prime 654587) := ⟨Elkies28.K28Z005.datum624.prime⟩
noncomputable def split : SplitData 654587 where
  t0 := Elkies28.K28Z005.datum624.translatedRoot
  t1 := Elkies28.K28Z005.datum625.translatedRoot
  t2 := Elkies28.K28Z005.datum626.translatedRoot
  exponent := Elkies28.K28Z005.datum624.exponent
  root0 := Elkies28.K28Z005.datum624.root
  root1 := Elkies28.K28Z005.datum625.root
  root2 := Elkies28.K28Z005.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53041, by decide⟩ ⟨53042, by decide⟩ ⟨53043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142498) = [(53041, 2), (53042, 2), (53043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum624 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum625 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum626 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum624 (mem265 Elkies28.K28Z005.datum624 hm0) ⟨53041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum625 (mem265 Elkies28.K28Z005.datum625 hm1) ⟨53042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum626 (mem265 Elkies28.K28Z005.datum626 hm2) ⟨53043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142498

namespace Row142499
local instance : Fact (Nat.Prime 654593) := ⟨Elkies28.K28Z005.datum627.prime⟩
noncomputable def split : SplitData 654593 where
  t0 := Elkies28.K28Z005.datum627.translatedRoot
  t1 := Elkies28.K28Z005.datum628.translatedRoot
  t2 := Elkies28.K28Z005.datum629.translatedRoot
  exponent := Elkies28.K28Z005.datum627.exponent
  root0 := Elkies28.K28Z005.datum627.root
  root1 := Elkies28.K28Z005.datum628.root
  root2 := Elkies28.K28Z005.datum629.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53044, by decide⟩ ⟨53045, by decide⟩ ⟨53046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142499) = [(53044, 2), (53045, 2), (53046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum627 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum628 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum629 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum627 (mem265 Elkies28.K28Z005.datum627 hm0) ⟨53044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum628 (mem265 Elkies28.K28Z005.datum628 hm1) ⟨53045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum629 (mem265 Elkies28.K28Z005.datum629 hm2) ⟨53046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142499

namespace Row142500
local instance : Fact (Nat.Prime 654679) := ⟨Elkies28.K28Z005.datum635.prime⟩
noncomputable def split : SplitData 654679 where
  t0 := Elkies28.K28Z005.datum635.translatedRoot
  t1 := Elkies28.K28Z005.datum636.translatedRoot
  t2 := Elkies28.K28Z005.datum637.translatedRoot
  exponent := Elkies28.K28Z005.datum635.exponent
  root0 := Elkies28.K28Z005.datum635.root
  root1 := Elkies28.K28Z005.datum636.root
  root2 := Elkies28.K28Z005.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53052, by decide⟩ ⟨53053, by decide⟩ ⟨53054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142500) = [(53052, 2), (53053, 2), (53054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum635 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum636 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum637 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum635 (mem265 Elkies28.K28Z005.datum635 hm0) ⟨53052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum636 (mem265 Elkies28.K28Z005.datum636 hm1) ⟨53053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum637 (mem265 Elkies28.K28Z005.datum637 hm2) ⟨53054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142500

namespace Row142501
local instance : Fact (Nat.Prime 654781) := ⟨Elkies28.K28Z005.datum642.prime⟩
noncomputable def split : SplitData 654781 where
  t0 := Elkies28.K28Z005.datum642.translatedRoot
  t1 := Elkies28.K28Z005.datum643.translatedRoot
  t2 := Elkies28.K28Z005.datum644.translatedRoot
  exponent := Elkies28.K28Z005.datum642.exponent
  root0 := Elkies28.K28Z005.datum642.root
  root1 := Elkies28.K28Z005.datum643.root
  root2 := Elkies28.K28Z005.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53059, by decide⟩ ⟨53060, by decide⟩ ⟨53061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142501) = [(53059, 2), (53060, 2), (53061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum642 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum643 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum644 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum642 (mem265 Elkies28.K28Z005.datum642 hm0) ⟨53059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum643 (mem265 Elkies28.K28Z005.datum643 hm1) ⟨53060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum644 (mem265 Elkies28.K28Z005.datum644 hm2) ⟨53061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142501

namespace Row142502
local instance : Fact (Nat.Prime 654839) := ⟨Elkies28.K28Z005.datum649.prime⟩
noncomputable def split : SplitData 654839 where
  t0 := Elkies28.K28Z005.datum649.translatedRoot
  t1 := Elkies28.K28Z005.datum650.translatedRoot
  t2 := Elkies28.K28Z005.datum651.translatedRoot
  exponent := Elkies28.K28Z005.datum649.exponent
  root0 := Elkies28.K28Z005.datum649.root
  root1 := Elkies28.K28Z005.datum650.root
  root2 := Elkies28.K28Z005.datum651.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53066, by decide⟩ ⟨53067, by decide⟩ ⟨53068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142502) = [(53066, 2), (53067, 2), (53068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum649 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum650 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum651 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum649 (mem265 Elkies28.K28Z005.datum649 hm0) ⟨53066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum650 (mem265 Elkies28.K28Z005.datum650 hm1) ⟨53067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum651 (mem265 Elkies28.K28Z005.datum651 hm2) ⟨53068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142502

namespace Row142503
local instance : Fact (Nat.Prime 654853) := ⟨Elkies28.K28Z005.datum652.prime⟩
noncomputable def split : SplitData 654853 where
  t0 := Elkies28.K28Z005.datum652.translatedRoot
  t1 := Elkies28.K28Z005.datum653.translatedRoot
  t2 := Elkies28.K28Z005.datum654.translatedRoot
  exponent := Elkies28.K28Z005.datum652.exponent
  root0 := Elkies28.K28Z005.datum652.root
  root1 := Elkies28.K28Z005.datum653.root
  root2 := Elkies28.K28Z005.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53069, by decide⟩ ⟨53070, by decide⟩ ⟨53071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142503) = [(53069, 2), (53070, 2), (53071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum652 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum653 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum654 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum652 (mem265 Elkies28.K28Z005.datum652 hm0) ⟨53069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum653 (mem265 Elkies28.K28Z005.datum653 hm1) ⟨53070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum654 (mem265 Elkies28.K28Z005.datum654 hm2) ⟨53071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142503

namespace Row142504
local instance : Fact (Nat.Prime 655229) := ⟨Elkies28.K28Z005.datum666.prime⟩
noncomputable def split : SplitData 655229 where
  t0 := Elkies28.K28Z005.datum666.translatedRoot
  t1 := Elkies28.K28Z005.datum667.translatedRoot
  t2 := Elkies28.K28Z005.datum668.translatedRoot
  exponent := Elkies28.K28Z005.datum666.exponent
  root0 := Elkies28.K28Z005.datum666.root
  root1 := Elkies28.K28Z005.datum667.root
  root2 := Elkies28.K28Z005.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53083, by decide⟩ ⟨53084, by decide⟩ ⟨53085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142504) = [(53083, 2), (53084, 2), (53085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum666 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum667 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum668 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum666 (mem265 Elkies28.K28Z005.datum666 hm0) ⟨53083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum667 (mem265 Elkies28.K28Z005.datum667 hm1) ⟨53084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum668 (mem265 Elkies28.K28Z005.datum668 hm2) ⟨53085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142504

namespace Row142505
local instance : Fact (Nat.Prime 655243) := ⟨Elkies28.K28Z005.datum670.prime⟩
noncomputable def split : SplitData 655243 where
  t0 := Elkies28.K28Z005.datum670.translatedRoot
  t1 := Elkies28.K28Z005.datum671.translatedRoot
  t2 := Elkies28.K28Z005.datum672.translatedRoot
  exponent := Elkies28.K28Z005.datum670.exponent
  root0 := Elkies28.K28Z005.datum670.root
  root1 := Elkies28.K28Z005.datum671.root
  root2 := Elkies28.K28Z005.datum672.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53087, by decide⟩ ⟨53088, by decide⟩ ⟨53089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142505) = [(53087, 2), (53088, 2), (53089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum670 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum671 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum672 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum670 (mem265 Elkies28.K28Z005.datum670 hm0) ⟨53087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum671 (mem265 Elkies28.K28Z005.datum671 hm1) ⟨53088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum672 (mem265 Elkies28.K28Z005.datum672 hm2) ⟨53089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142505

namespace Row142506
local instance : Fact (Nat.Prime 655267) := ⟨Elkies28.K28Z005.datum674.prime⟩
noncomputable def split : SplitData 655267 where
  t0 := Elkies28.K28Z005.datum674.translatedRoot
  t1 := Elkies28.K28Z005.datum675.translatedRoot
  t2 := Elkies28.K28Z005.datum676.translatedRoot
  exponent := Elkies28.K28Z005.datum674.exponent
  root0 := Elkies28.K28Z005.datum674.root
  root1 := Elkies28.K28Z005.datum675.root
  root2 := Elkies28.K28Z005.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53091, by decide⟩ ⟨53092, by decide⟩ ⟨53093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142506) = [(53091, 2), (53092, 2), (53093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum674 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum675 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum676 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum674 (mem265 Elkies28.K28Z005.datum674 hm0) ⟨53091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum675 (mem265 Elkies28.K28Z005.datum675 hm1) ⟨53092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum676 (mem265 Elkies28.K28Z005.datum676 hm2) ⟨53093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142506

namespace Row142507
local instance : Fact (Nat.Prime 655757) := ⟨Elkies28.K28Z005.datum700.prime⟩
noncomputable def split : SplitData 655757 where
  t0 := Elkies28.K28Z005.datum700.translatedRoot
  t1 := Elkies28.K28Z005.datum701.translatedRoot
  t2 := Elkies28.K28Z005.datum702.translatedRoot
  exponent := Elkies28.K28Z005.datum700.exponent
  root0 := Elkies28.K28Z005.datum700.root
  root1 := Elkies28.K28Z005.datum701.root
  root2 := Elkies28.K28Z005.datum702.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53117, by decide⟩ ⟨53118, by decide⟩ ⟨53119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142507) = [(53117, 2), (53118, 2), (53119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum700 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum701 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum702 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum700 (mem265 Elkies28.K28Z005.datum700 hm0) ⟨53117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum701 (mem265 Elkies28.K28Z005.datum701 hm1) ⟨53118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum702 (mem265 Elkies28.K28Z005.datum702 hm2) ⟨53119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142507

namespace Row142508
local instance : Fact (Nat.Prime 655909) := ⟨Elkies28.K28Z005.datum706.prime⟩
noncomputable def split : SplitData 655909 where
  t0 := Elkies28.K28Z005.datum706.translatedRoot
  t1 := Elkies28.K28Z005.datum707.translatedRoot
  t2 := Elkies28.K28Z005.datum708.translatedRoot
  exponent := Elkies28.K28Z005.datum706.exponent
  root0 := Elkies28.K28Z005.datum706.root
  root1 := Elkies28.K28Z005.datum707.root
  root2 := Elkies28.K28Z005.datum708.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53123, by decide⟩ ⟨53124, by decide⟩ ⟨53125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142508) = [(53123, 2), (53124, 2), (53125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum706 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum707 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum708 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum706 (mem265 Elkies28.K28Z005.datum706 hm0) ⟨53123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum707 (mem265 Elkies28.K28Z005.datum707 hm1) ⟨53124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum708 (mem265 Elkies28.K28Z005.datum708 hm2) ⟨53125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142508

namespace Row142509
local instance : Fact (Nat.Prime 655961) := ⟨Elkies28.K28Z005.datum711.prime⟩
noncomputable def split : SplitData 655961 where
  t0 := Elkies28.K28Z005.datum711.translatedRoot
  t1 := Elkies28.K28Z005.datum712.translatedRoot
  t2 := Elkies28.K28Z005.datum713.translatedRoot
  exponent := Elkies28.K28Z005.datum711.exponent
  root0 := Elkies28.K28Z005.datum711.root
  root1 := Elkies28.K28Z005.datum712.root
  root2 := Elkies28.K28Z005.datum713.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53128, by decide⟩ ⟨53129, by decide⟩ ⟨53130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142509) = [(53128, 2), (53129, 2), (53130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum711 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum712 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum713 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum711 (mem265 Elkies28.K28Z005.datum711 hm0) ⟨53128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum712 (mem265 Elkies28.K28Z005.datum712 hm1) ⟨53129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum713 (mem265 Elkies28.K28Z005.datum713 hm2) ⟨53130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142509

namespace Row142510
local instance : Fact (Nat.Prime 656237) := ⟨Elkies28.K28Z005.datum722.prime⟩
noncomputable def split : SplitData 656237 where
  t0 := Elkies28.K28Z005.datum722.translatedRoot
  t1 := Elkies28.K28Z005.datum723.translatedRoot
  t2 := Elkies28.K28Z005.datum724.translatedRoot
  exponent := Elkies28.K28Z005.datum722.exponent
  root0 := Elkies28.K28Z005.datum722.root
  root1 := Elkies28.K28Z005.datum723.root
  root2 := Elkies28.K28Z005.datum724.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53139, by decide⟩ ⟨53140, by decide⟩ ⟨53141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142510) = [(53139, 2), (53140, 2), (53141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum722 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum723 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum724 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum722 (mem265 Elkies28.K28Z005.datum722 hm0) ⟨53139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum723 (mem265 Elkies28.K28Z005.datum723 hm1) ⟨53140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum724 (mem265 Elkies28.K28Z005.datum724 hm2) ⟨53141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142510

namespace Row142511
local instance : Fact (Nat.Prime 656311) := ⟨Elkies28.K28Z005.datum730.prime⟩
noncomputable def split : SplitData 656311 where
  t0 := Elkies28.K28Z005.datum730.translatedRoot
  t1 := Elkies28.K28Z005.datum731.translatedRoot
  t2 := Elkies28.K28Z005.datum732.translatedRoot
  exponent := Elkies28.K28Z005.datum730.exponent
  root0 := Elkies28.K28Z005.datum730.root
  root1 := Elkies28.K28Z005.datum731.root
  root2 := Elkies28.K28Z005.datum732.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53147, by decide⟩ ⟨53148, by decide⟩ ⟨53149, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142511) = [(53147, 2), (53148, 2), (53149, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum730 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum731 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum732 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum730 (mem265 Elkies28.K28Z005.datum730 hm0) ⟨53147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum731 (mem265 Elkies28.K28Z005.datum731 hm1) ⟨53148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum732 (mem265 Elkies28.K28Z005.datum732 hm2) ⟨53149, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142511

namespace Row142512
local instance : Fact (Nat.Prime 656519) := ⟨Elkies28.K28Z005.datum743.prime⟩
noncomputable def split : SplitData 656519 where
  t0 := Elkies28.K28Z005.datum743.translatedRoot
  t1 := Elkies28.K28Z005.datum744.translatedRoot
  t2 := Elkies28.K28Z005.datum745.translatedRoot
  exponent := Elkies28.K28Z005.datum743.exponent
  root0 := Elkies28.K28Z005.datum743.root
  root1 := Elkies28.K28Z005.datum744.root
  root2 := Elkies28.K28Z005.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53160, by decide⟩ ⟨53161, by decide⟩ ⟨53162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142512) = [(53160, 2), (53161, 2), (53162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum743 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum744 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum745 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum743 (mem265 Elkies28.K28Z005.datum743 hm0) ⟨53160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum744 (mem265 Elkies28.K28Z005.datum744 hm1) ⟨53161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum745 (mem265 Elkies28.K28Z005.datum745 hm2) ⟨53162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142512

namespace Row142513
local instance : Fact (Nat.Prime 656527) := ⟨Elkies28.K28Z005.datum746.prime⟩
noncomputable def split : SplitData 656527 where
  t0 := Elkies28.K28Z005.datum746.translatedRoot
  t1 := Elkies28.K28Z005.datum747.translatedRoot
  t2 := Elkies28.K28Z005.datum748.translatedRoot
  exponent := Elkies28.K28Z005.datum746.exponent
  root0 := Elkies28.K28Z005.datum746.root
  root1 := Elkies28.K28Z005.datum747.root
  root2 := Elkies28.K28Z005.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53163, by decide⟩ ⟨53164, by decide⟩ ⟨53165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142513) = [(53163, 2), (53164, 2), (53165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum746 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum747 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum748 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum746 (mem265 Elkies28.K28Z005.datum746 hm0) ⟨53163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum747 (mem265 Elkies28.K28Z005.datum747 hm1) ⟨53164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum748 (mem265 Elkies28.K28Z005.datum748 hm2) ⟨53165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142513

namespace Row142514
local instance : Fact (Nat.Prime 656891) := ⟨Elkies28.K28Z005.datum761.prime⟩
noncomputable def split : SplitData 656891 where
  t0 := Elkies28.K28Z005.datum761.translatedRoot
  t1 := Elkies28.K28Z005.datum762.translatedRoot
  t2 := Elkies28.K28Z005.datum763.translatedRoot
  exponent := Elkies28.K28Z005.datum761.exponent
  root0 := Elkies28.K28Z005.datum761.root
  root1 := Elkies28.K28Z005.datum762.root
  root2 := Elkies28.K28Z005.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53178, by decide⟩ ⟨53179, by decide⟩ ⟨53180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142514) = [(53178, 2), (53179, 2), (53180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum761 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum762 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum763 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum761 (mem265 Elkies28.K28Z005.datum761 hm0) ⟨53178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum762 (mem265 Elkies28.K28Z005.datum762 hm1) ⟨53179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum763 (mem265 Elkies28.K28Z005.datum763 hm2) ⟨53180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142514

namespace Row142515
local instance : Fact (Nat.Prime 657049) := ⟨Elkies28.K28Z005.datum773.prime⟩
noncomputable def split : SplitData 657049 where
  t0 := Elkies28.K28Z005.datum773.translatedRoot
  t1 := Elkies28.K28Z005.datum774.translatedRoot
  t2 := Elkies28.K28Z005.datum775.translatedRoot
  exponent := Elkies28.K28Z005.datum773.exponent
  root0 := Elkies28.K28Z005.datum773.root
  root1 := Elkies28.K28Z005.datum774.root
  root2 := Elkies28.K28Z005.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53190, by decide⟩ ⟨53191, by decide⟩ ⟨53192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142515) = [(53190, 2), (53191, 2), (53192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum773 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum774 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum775 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum773 (mem265 Elkies28.K28Z005.datum773 hm0) ⟨53190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum774 (mem265 Elkies28.K28Z005.datum774 hm1) ⟨53191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum775 (mem265 Elkies28.K28Z005.datum775 hm2) ⟨53192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142515

namespace Row142516
local instance : Fact (Nat.Prime 657091) := ⟨Elkies28.K28Z005.datum777.prime⟩
noncomputable def split : SplitData 657091 where
  t0 := Elkies28.K28Z005.datum777.translatedRoot
  t1 := Elkies28.K28Z005.datum778.translatedRoot
  t2 := Elkies28.K28Z005.datum779.translatedRoot
  exponent := Elkies28.K28Z005.datum777.exponent
  root0 := Elkies28.K28Z005.datum777.root
  root1 := Elkies28.K28Z005.datum778.root
  root2 := Elkies28.K28Z005.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53194, by decide⟩ ⟨53195, by decide⟩ ⟨53196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142516) = [(53194, 2), (53195, 2), (53196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum777 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum778 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum779 ∈ Elkies28.K28C265.rawData := by simp [Elkies28.K28C265.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum777 (mem265 Elkies28.K28Z005.datum777 hm0) ⟨53194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum778 (mem265 Elkies28.K28Z005.datum778 hm1) ⟨53195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum779 (mem265 Elkies28.K28Z005.datum779 hm2) ⟨53196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142516

namespace Row142517
local instance : Fact (Nat.Prime 657323) := ⟨Elkies28.K28Z005.datum792.prime⟩
noncomputable def split : SplitData 657323 where
  t0 := Elkies28.K28Z005.datum792.translatedRoot
  t1 := Elkies28.K28Z005.datum793.translatedRoot
  t2 := Elkies28.K28Z005.datum794.translatedRoot
  exponent := Elkies28.K28Z005.datum792.exponent
  root0 := Elkies28.K28Z005.datum792.root
  root1 := Elkies28.K28Z005.datum793.root
  root2 := Elkies28.K28Z005.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53209, by decide⟩ ⟨53210, by decide⟩ ⟨53211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142517) = [(53209, 2), (53210, 2), (53211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum792 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum793 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum794 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum792 (mem266 Elkies28.K28Z005.datum792 hm0) ⟨53209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum793 (mem266 Elkies28.K28Z005.datum793 hm1) ⟨53210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum794 (mem266 Elkies28.K28Z005.datum794 hm2) ⟨53211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142517

namespace Row142518
local instance : Fact (Nat.Prime 657403) := ⟨Elkies28.K28Z005.datum798.prime⟩
noncomputable def split : SplitData 657403 where
  t0 := Elkies28.K28Z005.datum798.translatedRoot
  t1 := Elkies28.K28Z005.datum799.translatedRoot
  t2 := Elkies28.K28Z005.datum800.translatedRoot
  exponent := Elkies28.K28Z005.datum798.exponent
  root0 := Elkies28.K28Z005.datum798.root
  root1 := Elkies28.K28Z005.datum799.root
  root2 := Elkies28.K28Z005.datum800.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53215, by decide⟩ ⟨53216, by decide⟩ ⟨53217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142518) = [(53215, 2), (53216, 2), (53217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum798 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum799 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum800 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum798 (mem266 Elkies28.K28Z005.datum798 hm0) ⟨53215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum799 (mem266 Elkies28.K28Z005.datum799 hm1) ⟨53216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum800 (mem266 Elkies28.K28Z005.datum800 hm2) ⟨53217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142518

namespace Row142519
local instance : Fact (Nat.Prime 657523) := ⟨Elkies28.K28Z005.datum805.prime⟩
noncomputable def split : SplitData 657523 where
  t0 := Elkies28.K28Z005.datum805.translatedRoot
  t1 := Elkies28.K28Z005.datum806.translatedRoot
  t2 := Elkies28.K28Z005.datum807.translatedRoot
  exponent := Elkies28.K28Z005.datum805.exponent
  root0 := Elkies28.K28Z005.datum805.root
  root1 := Elkies28.K28Z005.datum806.root
  root2 := Elkies28.K28Z005.datum807.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53222, by decide⟩ ⟨53223, by decide⟩ ⟨53224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142519) = [(53222, 2), (53223, 2), (53224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum805 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum806 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum807 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum805 (mem266 Elkies28.K28Z005.datum805 hm0) ⟨53222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum806 (mem266 Elkies28.K28Z005.datum806 hm1) ⟨53223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum807 (mem266 Elkies28.K28Z005.datum807 hm2) ⟨53224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142519

namespace Row142520
local instance : Fact (Nat.Prime 657529) := ⟨Elkies28.K28Z005.datum808.prime⟩
noncomputable def split : SplitData 657529 where
  t0 := Elkies28.K28Z005.datum808.translatedRoot
  t1 := Elkies28.K28Z005.datum809.translatedRoot
  t2 := Elkies28.K28Z005.datum810.translatedRoot
  exponent := Elkies28.K28Z005.datum808.exponent
  root0 := Elkies28.K28Z005.datum808.root
  root1 := Elkies28.K28Z005.datum809.root
  root2 := Elkies28.K28Z005.datum810.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53225, by decide⟩ ⟨53226, by decide⟩ ⟨53227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142520) = [(53225, 2), (53226, 2), (53227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum808 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum809 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum810 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum808 (mem266 Elkies28.K28Z005.datum808 hm0) ⟨53225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum809 (mem266 Elkies28.K28Z005.datum809 hm1) ⟨53226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum810 (mem266 Elkies28.K28Z005.datum810 hm2) ⟨53227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142520

namespace Row142521
local instance : Fact (Nat.Prime 657581) := ⟨Elkies28.K28Z005.datum813.prime⟩
noncomputable def split : SplitData 657581 where
  t0 := Elkies28.K28Z005.datum813.translatedRoot
  t1 := Elkies28.K28Z005.datum814.translatedRoot
  t2 := Elkies28.K28Z005.datum815.translatedRoot
  exponent := Elkies28.K28Z005.datum813.exponent
  root0 := Elkies28.K28Z005.datum813.root
  root1 := Elkies28.K28Z005.datum814.root
  root2 := Elkies28.K28Z005.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53230, by decide⟩ ⟨53231, by decide⟩ ⟨53232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142521) = [(53230, 2), (53231, 2), (53232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum813 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum814 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum815 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum813 (mem266 Elkies28.K28Z005.datum813 hm0) ⟨53230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum814 (mem266 Elkies28.K28Z005.datum814 hm1) ⟨53231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum815 (mem266 Elkies28.K28Z005.datum815 hm2) ⟨53232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142521

namespace Row142522
local instance : Fact (Nat.Prime 657653) := ⟨Elkies28.K28Z005.datum820.prime⟩
noncomputable def split : SplitData 657653 where
  t0 := Elkies28.K28Z005.datum820.translatedRoot
  t1 := Elkies28.K28Z005.datum821.translatedRoot
  t2 := Elkies28.K28Z005.datum822.translatedRoot
  exponent := Elkies28.K28Z005.datum820.exponent
  root0 := Elkies28.K28Z005.datum820.root
  root1 := Elkies28.K28Z005.datum821.root
  root2 := Elkies28.K28Z005.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53237, by decide⟩ ⟨53238, by decide⟩ ⟨53239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142522) = [(53237, 2), (53238, 2), (53239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum820 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum821 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum822 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum820 (mem266 Elkies28.K28Z005.datum820 hm0) ⟨53237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum821 (mem266 Elkies28.K28Z005.datum821 hm1) ⟨53238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum822 (mem266 Elkies28.K28Z005.datum822 hm2) ⟨53239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142522

namespace Row142523
local instance : Fact (Nat.Prime 657911) := ⟨Elkies28.K28Z005.datum831.prime⟩
noncomputable def split : SplitData 657911 where
  t0 := Elkies28.K28Z005.datum831.translatedRoot
  t1 := Elkies28.K28Z005.datum832.translatedRoot
  t2 := Elkies28.K28Z005.datum833.translatedRoot
  exponent := Elkies28.K28Z005.datum831.exponent
  root0 := Elkies28.K28Z005.datum831.root
  root1 := Elkies28.K28Z005.datum832.root
  root2 := Elkies28.K28Z005.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53248, by decide⟩ ⟨53249, by decide⟩ ⟨53250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142523) = [(53248, 2), (53249, 2), (53250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum831 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum832 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum833 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum831 (mem266 Elkies28.K28Z005.datum831 hm0) ⟨53248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum832 (mem266 Elkies28.K28Z005.datum832 hm1) ⟨53249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum833 (mem266 Elkies28.K28Z005.datum833 hm2) ⟨53250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142523

namespace Row142524
local instance : Fact (Nat.Prime 657959) := ⟨Elkies28.K28Z005.datum836.prime⟩
noncomputable def split : SplitData 657959 where
  t0 := Elkies28.K28Z005.datum836.translatedRoot
  t1 := Elkies28.K28Z005.datum837.translatedRoot
  t2 := Elkies28.K28Z005.datum838.translatedRoot
  exponent := Elkies28.K28Z005.datum836.exponent
  root0 := Elkies28.K28Z005.datum836.root
  root1 := Elkies28.K28Z005.datum837.root
  root2 := Elkies28.K28Z005.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53253, by decide⟩ ⟨53254, by decide⟩ ⟨53255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142524) = [(53253, 2), (53254, 2), (53255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum836 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum837 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum838 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum836 (mem266 Elkies28.K28Z005.datum836 hm0) ⟨53253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum837 (mem266 Elkies28.K28Z005.datum837 hm1) ⟨53254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum838 (mem266 Elkies28.K28Z005.datum838 hm2) ⟨53255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142524

namespace Row142525
local instance : Fact (Nat.Prime 658127) := ⟨Elkies28.K28Z005.datum847.prime⟩
noncomputable def split : SplitData 658127 where
  t0 := Elkies28.K28Z005.datum847.translatedRoot
  t1 := Elkies28.K28Z005.datum848.translatedRoot
  t2 := Elkies28.K28Z005.datum849.translatedRoot
  exponent := Elkies28.K28Z005.datum847.exponent
  root0 := Elkies28.K28Z005.datum847.root
  root1 := Elkies28.K28Z005.datum848.root
  root2 := Elkies28.K28Z005.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53264, by decide⟩ ⟨53265, by decide⟩ ⟨53266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142525) = [(53264, 2), (53265, 2), (53266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum847 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum848 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum849 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum847 (mem266 Elkies28.K28Z005.datum847 hm0) ⟨53264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum848 (mem266 Elkies28.K28Z005.datum848 hm1) ⟨53265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum849 (mem266 Elkies28.K28Z005.datum849 hm2) ⟨53266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142525

namespace Row142526
local instance : Fact (Nat.Prime 658211) := ⟨Elkies28.K28Z005.datum856.prime⟩
noncomputable def split : SplitData 658211 where
  t0 := Elkies28.K28Z005.datum856.translatedRoot
  t1 := Elkies28.K28Z005.datum857.translatedRoot
  t2 := Elkies28.K28Z005.datum858.translatedRoot
  exponent := Elkies28.K28Z005.datum856.exponent
  root0 := Elkies28.K28Z005.datum856.root
  root1 := Elkies28.K28Z005.datum857.root
  root2 := Elkies28.K28Z005.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53273, by decide⟩ ⟨53274, by decide⟩ ⟨53275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142526) = [(53273, 2), (53274, 2), (53275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum856 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum857 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum858 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum856 (mem266 Elkies28.K28Z005.datum856 hm0) ⟨53273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum857 (mem266 Elkies28.K28Z005.datum857 hm1) ⟨53274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum858 (mem266 Elkies28.K28Z005.datum858 hm2) ⟨53275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142526

namespace Row142527
local instance : Fact (Nat.Prime 658247) := ⟨Elkies28.K28Z005.datum860.prime⟩
noncomputable def split : SplitData 658247 where
  t0 := Elkies28.K28Z005.datum860.translatedRoot
  t1 := Elkies28.K28Z005.datum861.translatedRoot
  t2 := Elkies28.K28Z005.datum862.translatedRoot
  exponent := Elkies28.K28Z005.datum860.exponent
  root0 := Elkies28.K28Z005.datum860.root
  root1 := Elkies28.K28Z005.datum861.root
  root2 := Elkies28.K28Z005.datum862.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53277, by decide⟩ ⟨53278, by decide⟩ ⟨53279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142527) = [(53277, 2), (53278, 2), (53279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum860 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum861 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum862 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum860 (mem266 Elkies28.K28Z005.datum860 hm0) ⟨53277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum861 (mem266 Elkies28.K28Z005.datum861 hm1) ⟨53278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum862 (mem266 Elkies28.K28Z005.datum862 hm2) ⟨53279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142527

namespace Row142528
local instance : Fact (Nat.Prime 658253) := ⟨Elkies28.K28Z005.datum863.prime⟩
noncomputable def split : SplitData 658253 where
  t0 := Elkies28.K28Z005.datum863.translatedRoot
  t1 := Elkies28.K28Z005.datum864.translatedRoot
  t2 := Elkies28.K28Z005.datum865.translatedRoot
  exponent := Elkies28.K28Z005.datum863.exponent
  root0 := Elkies28.K28Z005.datum863.root
  root1 := Elkies28.K28Z005.datum864.root
  root2 := Elkies28.K28Z005.datum865.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53280, by decide⟩ ⟨53281, by decide⟩ ⟨53282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142528) = [(53280, 2), (53281, 2), (53282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum863 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum864 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum865 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum863 (mem266 Elkies28.K28Z005.datum863 hm0) ⟨53280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum864 (mem266 Elkies28.K28Z005.datum864 hm1) ⟨53281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum865 (mem266 Elkies28.K28Z005.datum865 hm2) ⟨53282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142528

namespace Row142529
local instance : Fact (Nat.Prime 658403) := ⟨Elkies28.K28Z005.datum873.prime⟩
noncomputable def split : SplitData 658403 where
  t0 := Elkies28.K28Z005.datum873.translatedRoot
  t1 := Elkies28.K28Z005.datum874.translatedRoot
  t2 := Elkies28.K28Z005.datum875.translatedRoot
  exponent := Elkies28.K28Z005.datum873.exponent
  root0 := Elkies28.K28Z005.datum873.root
  root1 := Elkies28.K28Z005.datum874.root
  root2 := Elkies28.K28Z005.datum875.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53290, by decide⟩ ⟨53291, by decide⟩ ⟨53292, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142529) = [(53290, 2), (53291, 2), (53292, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum873 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum874 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum875 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum873 (mem266 Elkies28.K28Z005.datum873 hm0) ⟨53290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum874 (mem266 Elkies28.K28Z005.datum874 hm1) ⟨53291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum875 (mem266 Elkies28.K28Z005.datum875 hm2) ⟨53292, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142529

namespace Row142530
local instance : Fact (Nat.Prime 658453) := ⟨Elkies28.K28Z005.datum877.prime⟩
noncomputable def split : SplitData 658453 where
  t0 := Elkies28.K28Z005.datum877.translatedRoot
  t1 := Elkies28.K28Z005.datum878.translatedRoot
  t2 := Elkies28.K28Z005.datum879.translatedRoot
  exponent := Elkies28.K28Z005.datum877.exponent
  root0 := Elkies28.K28Z005.datum877.root
  root1 := Elkies28.K28Z005.datum878.root
  root2 := Elkies28.K28Z005.datum879.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53294, by decide⟩ ⟨53295, by decide⟩ ⟨53296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142530) = [(53294, 2), (53295, 2), (53296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum877 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum878 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum879 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum877 (mem266 Elkies28.K28Z005.datum877 hm0) ⟨53294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum878 (mem266 Elkies28.K28Z005.datum878 hm1) ⟨53295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum879 (mem266 Elkies28.K28Z005.datum879 hm2) ⟨53296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142530

namespace Row142531
local instance : Fact (Nat.Prime 658841) := ⟨Elkies28.K28Z005.datum893.prime⟩
noncomputable def split : SplitData 658841 where
  t0 := Elkies28.K28Z005.datum893.translatedRoot
  t1 := Elkies28.K28Z005.datum894.translatedRoot
  t2 := Elkies28.K28Z005.datum895.translatedRoot
  exponent := Elkies28.K28Z005.datum893.exponent
  root0 := Elkies28.K28Z005.datum893.root
  root1 := Elkies28.K28Z005.datum894.root
  root2 := Elkies28.K28Z005.datum895.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53310, by decide⟩ ⟨53311, by decide⟩ ⟨53312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142531) = [(53310, 2), (53311, 2), (53312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum893 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum894 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum895 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum893 (mem266 Elkies28.K28Z005.datum893 hm0) ⟨53310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum894 (mem266 Elkies28.K28Z005.datum894 hm1) ⟨53311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum895 (mem266 Elkies28.K28Z005.datum895 hm2) ⟨53312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142531

namespace Row142532
local instance : Fact (Nat.Prime 658961) := ⟨Elkies28.K28Z005.datum901.prime⟩
noncomputable def split : SplitData 658961 where
  t0 := Elkies28.K28Z005.datum901.translatedRoot
  t1 := Elkies28.K28Z005.datum902.translatedRoot
  t2 := Elkies28.K28Z005.datum903.translatedRoot
  exponent := Elkies28.K28Z005.datum901.exponent
  root0 := Elkies28.K28Z005.datum901.root
  root1 := Elkies28.K28Z005.datum902.root
  root2 := Elkies28.K28Z005.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53318, by decide⟩ ⟨53319, by decide⟩ ⟨53320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142532) = [(53318, 2), (53319, 2), (53320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum901 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum902 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum903 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum901 (mem266 Elkies28.K28Z005.datum901 hm0) ⟨53318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum902 (mem266 Elkies28.K28Z005.datum902 hm1) ⟨53319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum903 (mem266 Elkies28.K28Z005.datum903 hm2) ⟨53320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142532

namespace Row142533
local instance : Fact (Nat.Prime 658963) := ⟨Elkies28.K28Z005.datum904.prime⟩
noncomputable def split : SplitData 658963 where
  t0 := Elkies28.K28Z005.datum904.translatedRoot
  t1 := Elkies28.K28Z005.datum905.translatedRoot
  t2 := Elkies28.K28Z005.datum906.translatedRoot
  exponent := Elkies28.K28Z005.datum904.exponent
  root0 := Elkies28.K28Z005.datum904.root
  root1 := Elkies28.K28Z005.datum905.root
  root2 := Elkies28.K28Z005.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53321, by decide⟩ ⟨53322, by decide⟩ ⟨53323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142533) = [(53321, 2), (53322, 2), (53323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum904 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum905 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum906 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum904 (mem266 Elkies28.K28Z005.datum904 hm0) ⟨53321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum905 (mem266 Elkies28.K28Z005.datum905 hm1) ⟨53322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum906 (mem266 Elkies28.K28Z005.datum906 hm2) ⟨53323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142533

namespace Row142534
local instance : Fact (Nat.Prime 659059) := ⟨Elkies28.K28Z005.datum911.prime⟩
noncomputable def split : SplitData 659059 where
  t0 := Elkies28.K28Z005.datum911.translatedRoot
  t1 := Elkies28.K28Z005.datum912.translatedRoot
  t2 := Elkies28.K28Z005.datum913.translatedRoot
  exponent := Elkies28.K28Z005.datum911.exponent
  root0 := Elkies28.K28Z005.datum911.root
  root1 := Elkies28.K28Z005.datum912.root
  root2 := Elkies28.K28Z005.datum913.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53328, by decide⟩ ⟨53329, by decide⟩ ⟨53330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142534) = [(53328, 2), (53329, 2), (53330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum911 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum912 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum913 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum911 (mem266 Elkies28.K28Z005.datum911 hm0) ⟨53328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum912 (mem266 Elkies28.K28Z005.datum912 hm1) ⟨53329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum913 (mem266 Elkies28.K28Z005.datum913 hm2) ⟨53330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142534

namespace Row142535
local instance : Fact (Nat.Prime 659101) := ⟨Elkies28.K28Z005.datum916.prime⟩
noncomputable def split : SplitData 659101 where
  t0 := Elkies28.K28Z005.datum916.translatedRoot
  t1 := Elkies28.K28Z005.datum917.translatedRoot
  t2 := Elkies28.K28Z005.datum918.translatedRoot
  exponent := Elkies28.K28Z005.datum916.exponent
  root0 := Elkies28.K28Z005.datum916.root
  root1 := Elkies28.K28Z005.datum917.root
  root2 := Elkies28.K28Z005.datum918.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53333, by decide⟩ ⟨53334, by decide⟩ ⟨53335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142535) = [(53333, 2), (53334, 2), (53335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum916 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum917 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum918 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum916 (mem266 Elkies28.K28Z005.datum916 hm0) ⟨53333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum917 (mem266 Elkies28.K28Z005.datum917 hm1) ⟨53334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum918 (mem266 Elkies28.K28Z005.datum918 hm2) ⟨53335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142535

namespace Row142536
local instance : Fact (Nat.Prime 659327) := ⟨Elkies28.K28Z005.datum926.prime⟩
noncomputable def split : SplitData 659327 where
  t0 := Elkies28.K28Z005.datum926.translatedRoot
  t1 := Elkies28.K28Z005.datum927.translatedRoot
  t2 := Elkies28.K28Z005.datum928.translatedRoot
  exponent := Elkies28.K28Z005.datum926.exponent
  root0 := Elkies28.K28Z005.datum926.root
  root1 := Elkies28.K28Z005.datum927.root
  root2 := Elkies28.K28Z005.datum928.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53343, by decide⟩ ⟨53344, by decide⟩ ⟨53345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142536) = [(53343, 2), (53344, 2), (53345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum926 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum927 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum928 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum926 (mem266 Elkies28.K28Z005.datum926 hm0) ⟨53343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum927 (mem266 Elkies28.K28Z005.datum927 hm1) ⟨53344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum928 (mem266 Elkies28.K28Z005.datum928 hm2) ⟨53345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142536

namespace Row142537
local instance : Fact (Nat.Prime 659419) := ⟨Elkies28.K28Z005.datum931.prime⟩
noncomputable def split : SplitData 659419 where
  t0 := Elkies28.K28Z005.datum931.translatedRoot
  t1 := Elkies28.K28Z005.datum932.translatedRoot
  t2 := Elkies28.K28Z005.datum933.translatedRoot
  exponent := Elkies28.K28Z005.datum931.exponent
  root0 := Elkies28.K28Z005.datum931.root
  root1 := Elkies28.K28Z005.datum932.root
  root2 := Elkies28.K28Z005.datum933.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53348, by decide⟩ ⟨53349, by decide⟩ ⟨53350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142537) = [(53348, 2), (53349, 2), (53350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum931 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum932 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum933 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum931 (mem266 Elkies28.K28Z005.datum931 hm0) ⟨53348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum932 (mem266 Elkies28.K28Z005.datum932 hm1) ⟨53349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum933 (mem266 Elkies28.K28Z005.datum933 hm2) ⟨53350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142537

namespace Row142538
local instance : Fact (Nat.Prime 659437) := ⟨Elkies28.K28Z005.datum935.prime⟩
noncomputable def split : SplitData 659437 where
  t0 := Elkies28.K28Z005.datum935.translatedRoot
  t1 := Elkies28.K28Z005.datum936.translatedRoot
  t2 := Elkies28.K28Z005.datum937.translatedRoot
  exponent := Elkies28.K28Z005.datum935.exponent
  root0 := Elkies28.K28Z005.datum935.root
  root1 := Elkies28.K28Z005.datum936.root
  root2 := Elkies28.K28Z005.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53352, by decide⟩ ⟨53353, by decide⟩ ⟨53354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142538) = [(53352, 2), (53353, 2), (53354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum935 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum936 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum937 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum935 (mem266 Elkies28.K28Z005.datum935 hm0) ⟨53352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum936 (mem266 Elkies28.K28Z005.datum936 hm1) ⟨53353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum937 (mem266 Elkies28.K28Z005.datum937 hm2) ⟨53354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142538

namespace Row142539
local instance : Fact (Nat.Prime 659521) := ⟨Elkies28.K28Z005.datum941.prime⟩
noncomputable def split : SplitData 659521 where
  t0 := Elkies28.K28Z005.datum941.translatedRoot
  t1 := Elkies28.K28Z005.datum942.translatedRoot
  t2 := Elkies28.K28Z005.datum943.translatedRoot
  exponent := Elkies28.K28Z005.datum941.exponent
  root0 := Elkies28.K28Z005.datum941.root
  root1 := Elkies28.K28Z005.datum942.root
  root2 := Elkies28.K28Z005.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53358, by decide⟩ ⟨53359, by decide⟩ ⟨53360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142539) = [(53358, 2), (53359, 2), (53360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum941 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum942 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum943 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum941 (mem266 Elkies28.K28Z005.datum941 hm0) ⟨53358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum942 (mem266 Elkies28.K28Z005.datum942 hm1) ⟨53359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum943 (mem266 Elkies28.K28Z005.datum943 hm2) ⟨53360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142539

namespace Row142540
local instance : Fact (Nat.Prime 659539) := ⟨Elkies28.K28Z005.datum945.prime⟩
noncomputable def split : SplitData 659539 where
  t0 := Elkies28.K28Z005.datum945.translatedRoot
  t1 := Elkies28.K28Z005.datum946.translatedRoot
  t2 := Elkies28.K28Z005.datum947.translatedRoot
  exponent := Elkies28.K28Z005.datum945.exponent
  root0 := Elkies28.K28Z005.datum945.root
  root1 := Elkies28.K28Z005.datum946.root
  root2 := Elkies28.K28Z005.datum947.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53362, by decide⟩ ⟨53363, by decide⟩ ⟨53364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142540) = [(53362, 2), (53363, 2), (53364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum945 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum946 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum947 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum945 (mem266 Elkies28.K28Z005.datum945 hm0) ⟨53362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum946 (mem266 Elkies28.K28Z005.datum946 hm1) ⟨53363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum947 (mem266 Elkies28.K28Z005.datum947 hm2) ⟨53364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142540

namespace Row142541
local instance : Fact (Nat.Prime 659783) := ⟨Elkies28.K28Z005.datum963.prime⟩
noncomputable def split : SplitData 659783 where
  t0 := Elkies28.K28Z005.datum963.translatedRoot
  t1 := Elkies28.K28Z005.datum964.translatedRoot
  t2 := Elkies28.K28Z005.datum965.translatedRoot
  exponent := Elkies28.K28Z005.datum963.exponent
  root0 := Elkies28.K28Z005.datum963.root
  root1 := Elkies28.K28Z005.datum964.root
  root2 := Elkies28.K28Z005.datum965.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53380, by decide⟩ ⟨53381, by decide⟩ ⟨53382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142541) = [(53380, 2), (53381, 2), (53382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum963 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum964 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum965 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum963 (mem266 Elkies28.K28Z005.datum963 hm0) ⟨53380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum964 (mem266 Elkies28.K28Z005.datum964 hm1) ⟨53381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum965 (mem266 Elkies28.K28Z005.datum965 hm2) ⟨53382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142541

namespace Row142542
local instance : Fact (Nat.Prime 659947) := ⟨Elkies28.K28Z005.datum973.prime⟩
noncomputable def split : SplitData 659947 where
  t0 := Elkies28.K28Z005.datum973.translatedRoot
  t1 := Elkies28.K28Z005.datum974.translatedRoot
  t2 := Elkies28.K28Z005.datum975.translatedRoot
  exponent := Elkies28.K28Z005.datum973.exponent
  root0 := Elkies28.K28Z005.datum973.root
  root1 := Elkies28.K28Z005.datum974.root
  root2 := Elkies28.K28Z005.datum975.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53390, by decide⟩ ⟨53391, by decide⟩ ⟨53392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142542) = [(53390, 2), (53391, 2), (53392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum973 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum974 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum975 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum973 (mem266 Elkies28.K28Z005.datum973 hm0) ⟨53390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum974 (mem266 Elkies28.K28Z005.datum974 hm1) ⟨53391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum975 (mem266 Elkies28.K28Z005.datum975 hm2) ⟨53392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142542

namespace Row142543
local instance : Fact (Nat.Prime 659951) := ⟨Elkies28.K28Z005.datum976.prime⟩
noncomputable def split : SplitData 659951 where
  t0 := Elkies28.K28Z005.datum976.translatedRoot
  t1 := Elkies28.K28Z005.datum977.translatedRoot
  t2 := Elkies28.K28Z005.datum978.translatedRoot
  exponent := Elkies28.K28Z005.datum976.exponent
  root0 := Elkies28.K28Z005.datum976.root
  root1 := Elkies28.K28Z005.datum977.root
  root2 := Elkies28.K28Z005.datum978.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53393, by decide⟩ ⟨53394, by decide⟩ ⟨53395, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142543) = [(53393, 2), (53394, 2), (53395, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum976 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum977 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum978 ∈ Elkies28.K28C266.rawData := by simp [Elkies28.K28C266.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum976 (mem266 Elkies28.K28Z005.datum976 hm0) ⟨53393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum977 (mem266 Elkies28.K28Z005.datum977 hm1) ⟨53394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum978 (mem266 Elkies28.K28Z005.datum978 hm2) ⟨53395, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142543

namespace Row142544
local instance : Fact (Nat.Prime 660073) := ⟨Elkies28.K28Z005.datum987.prime⟩
noncomputable def split : SplitData 660073 where
  t0 := Elkies28.K28Z005.datum987.translatedRoot
  t1 := Elkies28.K28Z005.datum988.translatedRoot
  t2 := Elkies28.K28Z005.datum989.translatedRoot
  exponent := Elkies28.K28Z005.datum987.exponent
  root0 := Elkies28.K28Z005.datum987.root
  root1 := Elkies28.K28Z005.datum988.root
  root2 := Elkies28.K28Z005.datum989.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53404, by decide⟩ ⟨53405, by decide⟩ ⟨53406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142544) = [(53404, 2), (53405, 2), (53406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum987 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum988 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum989 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum987 (mem267 Elkies28.K28Z005.datum987 hm0) ⟨53404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum988 (mem267 Elkies28.K28Z005.datum988 hm1) ⟨53405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum989 (mem267 Elkies28.K28Z005.datum989 hm2) ⟨53406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142544

namespace Row142545
local instance : Fact (Nat.Prime 660241) := ⟨Elkies28.K28Z005.datum998.prime⟩
noncomputable def split : SplitData 660241 where
  t0 := Elkies28.K28Z005.datum998.translatedRoot
  t1 := Elkies28.K28Z005.datum999.translatedRoot
  t2 := Elkies28.K28Z006.datum000.translatedRoot
  exponent := Elkies28.K28Z005.datum998.exponent
  root0 := Elkies28.K28Z005.datum998.root
  root1 := Elkies28.K28Z005.datum999.root
  root2 := Elkies28.K28Z006.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53415, by decide⟩ ⟨53416, by decide⟩ ⟨53417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142545) = [(53415, 2), (53416, 2), (53417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum998 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum999 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum000 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z005.datum998 (mem267 Elkies28.K28Z005.datum998 hm0) ⟨53415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z005.datum999 (mem267 Elkies28.K28Z005.datum999 hm1) ⟨53416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum000 (mem267 Elkies28.K28Z006.datum000 hm2) ⟨53417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142545

namespace Row142546
local instance : Fact (Nat.Prime 660409) := ⟨Elkies28.K28Z006.datum007.prime⟩
noncomputable def split : SplitData 660409 where
  t0 := Elkies28.K28Z006.datum007.translatedRoot
  t1 := Elkies28.K28Z006.datum008.translatedRoot
  t2 := Elkies28.K28Z006.datum009.translatedRoot
  exponent := Elkies28.K28Z006.datum007.exponent
  root0 := Elkies28.K28Z006.datum007.root
  root1 := Elkies28.K28Z006.datum008.root
  root2 := Elkies28.K28Z006.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53424, by decide⟩ ⟨53425, by decide⟩ ⟨53426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142546) = [(53424, 2), (53425, 2), (53426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum007 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum008 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum009 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum007 (mem267 Elkies28.K28Z006.datum007 hm0) ⟨53424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum008 (mem267 Elkies28.K28Z006.datum008 hm1) ⟨53425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum009 (mem267 Elkies28.K28Z006.datum009 hm2) ⟨53426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142546

namespace Row142547
local instance : Fact (Nat.Prime 660503) := ⟨Elkies28.K28Z006.datum011.prime⟩
noncomputable def split : SplitData 660503 where
  t0 := Elkies28.K28Z006.datum011.translatedRoot
  t1 := Elkies28.K28Z006.datum012.translatedRoot
  t2 := Elkies28.K28Z006.datum013.translatedRoot
  exponent := Elkies28.K28Z006.datum011.exponent
  root0 := Elkies28.K28Z006.datum011.root
  root1 := Elkies28.K28Z006.datum012.root
  root2 := Elkies28.K28Z006.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨53428, by decide⟩ ⟨53429, by decide⟩ ⟨53430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142547) = [(53428, 2), (53429, 2), (53430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum011 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum012 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum013 ∈ Elkies28.K28C267.rawData := by simp [Elkies28.K28C267.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z006.datum011 (mem267 Elkies28.K28Z006.datum011 hm0) ⟨53428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum012 (mem267 Elkies28.K28Z006.datum012 hm1) ⟨53429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z006.datum013 (mem267 Elkies28.K28Z006.datum013 hm2) ⟨53430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142547

def part000 : List (Fin 149155) := [rowFin 142448, rowFin 142449, rowFin 142450, rowFin 142451, rowFin 142452, rowFin 142453, rowFin 142454, rowFin 142455, rowFin 142456, rowFin 142457]

def part001 : List (Fin 149155) := [rowFin 142458, rowFin 142459, rowFin 142460, rowFin 142461, rowFin 142462, rowFin 142463, rowFin 142464, rowFin 142465, rowFin 142466, rowFin 142467]

def part002 : List (Fin 149155) := [rowFin 142468, rowFin 142469, rowFin 142470, rowFin 142471, rowFin 142472, rowFin 142473, rowFin 142474, rowFin 142475, rowFin 142476, rowFin 142477]

def part003 : List (Fin 149155) := [rowFin 142478, rowFin 142479, rowFin 142480, rowFin 142481, rowFin 142482, rowFin 142483, rowFin 142484, rowFin 142485, rowFin 142486, rowFin 142487]

def part004 : List (Fin 149155) := [rowFin 142488, rowFin 142489, rowFin 142490, rowFin 142491, rowFin 142492, rowFin 142493, rowFin 142494, rowFin 142495, rowFin 142496, rowFin 142497]

def part005 : List (Fin 149155) := [rowFin 142498, rowFin 142499, rowFin 142500, rowFin 142501, rowFin 142502, rowFin 142503, rowFin 142504, rowFin 142505, rowFin 142506, rowFin 142507]

def part006 : List (Fin 149155) := [rowFin 142508, rowFin 142509, rowFin 142510, rowFin 142511, rowFin 142512, rowFin 142513, rowFin 142514, rowFin 142515, rowFin 142516, rowFin 142517]

def part007 : List (Fin 149155) := [rowFin 142518, rowFin 142519, rowFin 142520, rowFin 142521, rowFin 142522, rowFin 142523, rowFin 142524, rowFin 142525, rowFin 142526, rowFin 142527]

def part008 : List (Fin 149155) := [rowFin 142528, rowFin 142529, rowFin 142530, rowFin 142531, rowFin 142532, rowFin 142533, rowFin 142534, rowFin 142535, rowFin 142536, rowFin 142537]

def part009 : List (Fin 149155) := [rowFin 142538, rowFin 142539, rowFin 142540, rowFin 142541, rowFin 142542, rowFin 142543, rowFin 142544, rowFin 142545, rowFin 142546, rowFin 142547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142448.done (And.intro Row142449.done (And.intro Row142450.done (And.intro Row142451.done (And.intro Row142452.done (And.intro Row142453.done (And.intro Row142454.done (And.intro Row142455.done (And.intro Row142456.done (Row142457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142458.done (And.intro Row142459.done (And.intro Row142460.done (And.intro Row142461.done (And.intro Row142462.done (And.intro Row142463.done (And.intro Row142464.done (And.intro Row142465.done (And.intro Row142466.done (Row142467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142468.done (And.intro Row142469.done (And.intro Row142470.done (And.intro Row142471.done (And.intro Row142472.done (And.intro Row142473.done (And.intro Row142474.done (And.intro Row142475.done (And.intro Row142476.done (Row142477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142478.done (And.intro Row142479.done (And.intro Row142480.done (And.intro Row142481.done (And.intro Row142482.done (And.intro Row142483.done (And.intro Row142484.done (And.intro Row142485.done (And.intro Row142486.done (Row142487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142488.done (And.intro Row142489.done (And.intro Row142490.done (And.intro Row142491.done (And.intro Row142492.done (And.intro Row142493.done (And.intro Row142494.done (And.intro Row142495.done (And.intro Row142496.done (Row142497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142498.done (And.intro Row142499.done (And.intro Row142500.done (And.intro Row142501.done (And.intro Row142502.done (And.intro Row142503.done (And.intro Row142504.done (And.intro Row142505.done (And.intro Row142506.done (Row142507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142508.done (And.intro Row142509.done (And.intro Row142510.done (And.intro Row142511.done (And.intro Row142512.done (And.intro Row142513.done (And.intro Row142514.done (And.intro Row142515.done (And.intro Row142516.done (Row142517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142518.done (And.intro Row142519.done (And.intro Row142520.done (And.intro Row142521.done (And.intro Row142522.done (And.intro Row142523.done (And.intro Row142524.done (And.intro Row142525.done (And.intro Row142526.done (Row142527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142528.done (And.intro Row142529.done (And.intro Row142530.done (And.intro Row142531.done (And.intro Row142532.done (And.intro Row142533.done (And.intro Row142534.done (And.intro Row142535.done (And.intro Row142536.done (Row142537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142538.done (And.intro Row142539.done (And.intro Row142540.done (And.intro Row142541.done (And.intro Row142542.done (And.intro Row142543.done (And.intro Row142544.done (And.intro Row142545.done (And.intro Row142546.done (Row142547.done)))))))))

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
end Elkies28.ScalarShards.G089
