import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q029
import roots.K28Q030
import roots.K28Q031

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G050
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem146 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C146.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem147 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C147.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem148 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C148.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem149 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C149.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem150 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C150.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row138548
local instance : Fact (Nat.Prime 342413) := ⟨Elkies28.K28Q029.datum342.prime⟩
noncomputable def split : SplitData 342413 where
  t0 := Elkies28.K28Q029.datum342.translatedRoot
  t1 := Elkies28.K28Q029.datum343.translatedRoot
  t2 := Elkies28.K28Q029.datum344.translatedRoot
  exponent := Elkies28.K28Q029.datum342.exponent
  root0 := Elkies28.K28Q029.datum342.root
  root1 := Elkies28.K28Q029.datum343.root
  root2 := Elkies28.K28Q029.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29359, by decide⟩ ⟨29360, by decide⟩ ⟨29361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138548) = [(29359, 2), (29360, 2), (29361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum342 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum343 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum344 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum342 (mem146 Elkies28.K28Q029.datum342 hm0) ⟨29359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum343 (mem146 Elkies28.K28Q029.datum343 hm1) ⟨29360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum344 (mem146 Elkies28.K28Q029.datum344 hm2) ⟨29361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138548

namespace Row138549
local instance : Fact (Nat.Prime 342469) := ⟨Elkies28.K28Q029.datum347.prime⟩
noncomputable def split : SplitData 342469 where
  t0 := Elkies28.K28Q029.datum347.translatedRoot
  t1 := Elkies28.K28Q029.datum348.translatedRoot
  t2 := Elkies28.K28Q029.datum349.translatedRoot
  exponent := Elkies28.K28Q029.datum347.exponent
  root0 := Elkies28.K28Q029.datum347.root
  root1 := Elkies28.K28Q029.datum348.root
  root2 := Elkies28.K28Q029.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29364, by decide⟩ ⟨29365, by decide⟩ ⟨29366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138549) = [(29364, 2), (29365, 2), (29366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum347 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum348 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum349 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum347 (mem146 Elkies28.K28Q029.datum347 hm0) ⟨29364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum348 (mem146 Elkies28.K28Q029.datum348 hm1) ⟨29365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum349 (mem146 Elkies28.K28Q029.datum349 hm2) ⟨29366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138549

namespace Row138550
local instance : Fact (Nat.Prime 342497) := ⟨Elkies28.K28Q029.datum351.prime⟩
noncomputable def split : SplitData 342497 where
  t0 := Elkies28.K28Q029.datum351.translatedRoot
  t1 := Elkies28.K28Q029.datum352.translatedRoot
  t2 := Elkies28.K28Q029.datum353.translatedRoot
  exponent := Elkies28.K28Q029.datum351.exponent
  root0 := Elkies28.K28Q029.datum351.root
  root1 := Elkies28.K28Q029.datum352.root
  root2 := Elkies28.K28Q029.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29368, by decide⟩ ⟨29369, by decide⟩ ⟨29370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138550) = [(29368, 2), (29369, 2), (29370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum351 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum352 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum353 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum351 (mem146 Elkies28.K28Q029.datum351 hm0) ⟨29368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum352 (mem146 Elkies28.K28Q029.datum352 hm1) ⟨29369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum353 (mem146 Elkies28.K28Q029.datum353 hm2) ⟨29370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138550

namespace Row138551
local instance : Fact (Nat.Prime 342653) := ⟨Elkies28.K28Q029.datum360.prime⟩
noncomputable def split : SplitData 342653 where
  t0 := Elkies28.K28Q029.datum360.translatedRoot
  t1 := Elkies28.K28Q029.datum361.translatedRoot
  t2 := Elkies28.K28Q029.datum362.translatedRoot
  exponent := Elkies28.K28Q029.datum360.exponent
  root0 := Elkies28.K28Q029.datum360.root
  root1 := Elkies28.K28Q029.datum361.root
  root2 := Elkies28.K28Q029.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29377, by decide⟩ ⟨29378, by decide⟩ ⟨29379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138551) = [(29377, 2), (29378, 2), (29379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum360 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum361 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum362 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum360 (mem146 Elkies28.K28Q029.datum360 hm0) ⟨29377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum361 (mem146 Elkies28.K28Q029.datum361 hm1) ⟨29378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum362 (mem146 Elkies28.K28Q029.datum362 hm2) ⟨29379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138551

namespace Row138552
local instance : Fact (Nat.Prime 342733) := ⟨Elkies28.K28Q029.datum368.prime⟩
noncomputable def split : SplitData 342733 where
  t0 := Elkies28.K28Q029.datum368.translatedRoot
  t1 := Elkies28.K28Q029.datum369.translatedRoot
  t2 := Elkies28.K28Q029.datum370.translatedRoot
  exponent := Elkies28.K28Q029.datum368.exponent
  root0 := Elkies28.K28Q029.datum368.root
  root1 := Elkies28.K28Q029.datum369.root
  root2 := Elkies28.K28Q029.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29385, by decide⟩ ⟨29386, by decide⟩ ⟨29387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138552) = [(29385, 2), (29386, 2), (29387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum368 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum369 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum370 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum368 (mem146 Elkies28.K28Q029.datum368 hm0) ⟨29385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum369 (mem146 Elkies28.K28Q029.datum369 hm1) ⟨29386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum370 (mem146 Elkies28.K28Q029.datum370 hm2) ⟨29387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138552

namespace Row138553
local instance : Fact (Nat.Prime 342899) := ⟨Elkies28.K28Q029.datum375.prime⟩
noncomputable def split : SplitData 342899 where
  t0 := Elkies28.K28Q029.datum375.translatedRoot
  t1 := Elkies28.K28Q029.datum376.translatedRoot
  t2 := Elkies28.K28Q029.datum377.translatedRoot
  exponent := Elkies28.K28Q029.datum375.exponent
  root0 := Elkies28.K28Q029.datum375.root
  root1 := Elkies28.K28Q029.datum376.root
  root2 := Elkies28.K28Q029.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29392, by decide⟩ ⟨29393, by decide⟩ ⟨29394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138553) = [(29392, 2), (29393, 2), (29394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum375 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum376 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum377 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum375 (mem146 Elkies28.K28Q029.datum375 hm0) ⟨29392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum376 (mem146 Elkies28.K28Q029.datum376 hm1) ⟨29393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum377 (mem146 Elkies28.K28Q029.datum377 hm2) ⟨29394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138553

namespace Row138554
local instance : Fact (Nat.Prime 343153) := ⟨Elkies28.K28Q029.datum388.prime⟩
noncomputable def split : SplitData 343153 where
  t0 := Elkies28.K28Q029.datum388.translatedRoot
  t1 := Elkies28.K28Q029.datum389.translatedRoot
  t2 := Elkies28.K28Q029.datum390.translatedRoot
  exponent := Elkies28.K28Q029.datum388.exponent
  root0 := Elkies28.K28Q029.datum388.root
  root1 := Elkies28.K28Q029.datum389.root
  root2 := Elkies28.K28Q029.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29405, by decide⟩ ⟨29406, by decide⟩ ⟨29407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138554) = [(29405, 2), (29406, 2), (29407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum388 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum389 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum390 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum388 (mem147 Elkies28.K28Q029.datum388 hm0) ⟨29405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum389 (mem147 Elkies28.K28Q029.datum389 hm1) ⟨29406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum390 (mem147 Elkies28.K28Q029.datum390 hm2) ⟨29407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138554

namespace Row138555
local instance : Fact (Nat.Prime 343199) := ⟨Elkies28.K28Q029.datum392.prime⟩
noncomputable def split : SplitData 343199 where
  t0 := Elkies28.K28Q029.datum392.translatedRoot
  t1 := Elkies28.K28Q029.datum393.translatedRoot
  t2 := Elkies28.K28Q029.datum394.translatedRoot
  exponent := Elkies28.K28Q029.datum392.exponent
  root0 := Elkies28.K28Q029.datum392.root
  root1 := Elkies28.K28Q029.datum393.root
  root2 := Elkies28.K28Q029.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29409, by decide⟩ ⟨29410, by decide⟩ ⟨29411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138555) = [(29409, 2), (29410, 2), (29411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum392 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum393 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum394 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum392 (mem147 Elkies28.K28Q029.datum392 hm0) ⟨29409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum393 (mem147 Elkies28.K28Q029.datum393 hm1) ⟨29410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum394 (mem147 Elkies28.K28Q029.datum394 hm2) ⟨29411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138555

namespace Row138556
local instance : Fact (Nat.Prime 343243) := ⟨Elkies28.K28Q029.datum396.prime⟩
noncomputable def split : SplitData 343243 where
  t0 := Elkies28.K28Q029.datum396.translatedRoot
  t1 := Elkies28.K28Q029.datum397.translatedRoot
  t2 := Elkies28.K28Q029.datum398.translatedRoot
  exponent := Elkies28.K28Q029.datum396.exponent
  root0 := Elkies28.K28Q029.datum396.root
  root1 := Elkies28.K28Q029.datum397.root
  root2 := Elkies28.K28Q029.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29413, by decide⟩ ⟨29414, by decide⟩ ⟨29415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138556) = [(29413, 2), (29414, 2), (29415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum396 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum397 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum398 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum396 (mem147 Elkies28.K28Q029.datum396 hm0) ⟨29413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum397 (mem147 Elkies28.K28Q029.datum397 hm1) ⟨29414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum398 (mem147 Elkies28.K28Q029.datum398 hm2) ⟨29415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138556

namespace Row138557
local instance : Fact (Nat.Prime 343289) := ⟨Elkies28.K28Q030.datum001.prime⟩
noncomputable def split : SplitData 343289 where
  t0 := Elkies28.K28Q030.datum001.translatedRoot
  t1 := Elkies28.K28Q030.datum002.translatedRoot
  t2 := Elkies28.K28Q030.datum003.translatedRoot
  exponent := Elkies28.K28Q030.datum001.exponent
  root0 := Elkies28.K28Q030.datum001.root
  root1 := Elkies28.K28Q030.datum002.root
  root2 := Elkies28.K28Q030.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29418, by decide⟩ ⟨29419, by decide⟩ ⟨29420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138557) = [(29418, 2), (29419, 2), (29420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum001 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum002 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum003 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum001 (mem147 Elkies28.K28Q030.datum001 hm0) ⟨29418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum002 (mem147 Elkies28.K28Q030.datum002 hm1) ⟨29419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum003 (mem147 Elkies28.K28Q030.datum003 hm2) ⟨29420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138557

namespace Row138558
local instance : Fact (Nat.Prime 343307) := ⟨Elkies28.K28Q030.datum005.prime⟩
noncomputable def split : SplitData 343307 where
  t0 := Elkies28.K28Q030.datum005.translatedRoot
  t1 := Elkies28.K28Q030.datum006.translatedRoot
  t2 := Elkies28.K28Q030.datum007.translatedRoot
  exponent := Elkies28.K28Q030.datum005.exponent
  root0 := Elkies28.K28Q030.datum005.root
  root1 := Elkies28.K28Q030.datum006.root
  root2 := Elkies28.K28Q030.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29422, by decide⟩ ⟨29423, by decide⟩ ⟨29424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138558) = [(29422, 2), (29423, 2), (29424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum005 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum006 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum007 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum005 (mem147 Elkies28.K28Q030.datum005 hm0) ⟨29422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum006 (mem147 Elkies28.K28Q030.datum006 hm1) ⟨29423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum007 (mem147 Elkies28.K28Q030.datum007 hm2) ⟨29424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138558

namespace Row138559
local instance : Fact (Nat.Prime 343373) := ⟨Elkies28.K28Q030.datum012.prime⟩
noncomputable def split : SplitData 343373 where
  t0 := Elkies28.K28Q030.datum012.translatedRoot
  t1 := Elkies28.K28Q030.datum013.translatedRoot
  t2 := Elkies28.K28Q030.datum014.translatedRoot
  exponent := Elkies28.K28Q030.datum012.exponent
  root0 := Elkies28.K28Q030.datum012.root
  root1 := Elkies28.K28Q030.datum013.root
  root2 := Elkies28.K28Q030.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29429, by decide⟩ ⟨29430, by decide⟩ ⟨29431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138559) = [(29429, 2), (29430, 2), (29431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum012 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum013 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum014 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum012 (mem147 Elkies28.K28Q030.datum012 hm0) ⟨29429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum013 (mem147 Elkies28.K28Q030.datum013 hm1) ⟨29430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum014 (mem147 Elkies28.K28Q030.datum014 hm2) ⟨29431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138559

namespace Row138560
local instance : Fact (Nat.Prime 343393) := ⟨Elkies28.K28Q030.datum018.prime⟩
noncomputable def split : SplitData 343393 where
  t0 := Elkies28.K28Q030.datum018.translatedRoot
  t1 := Elkies28.K28Q030.datum019.translatedRoot
  t2 := Elkies28.K28Q030.datum020.translatedRoot
  exponent := Elkies28.K28Q030.datum018.exponent
  root0 := Elkies28.K28Q030.datum018.root
  root1 := Elkies28.K28Q030.datum019.root
  root2 := Elkies28.K28Q030.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29435, by decide⟩ ⟨29436, by decide⟩ ⟨29437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138560) = [(29435, 2), (29436, 2), (29437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum018 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum019 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum020 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum018 (mem147 Elkies28.K28Q030.datum018 hm0) ⟨29435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum019 (mem147 Elkies28.K28Q030.datum019 hm1) ⟨29436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum020 (mem147 Elkies28.K28Q030.datum020 hm2) ⟨29437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138560

namespace Row138561
local instance : Fact (Nat.Prime 343481) := ⟨Elkies28.K28Q030.datum024.prime⟩
noncomputable def split : SplitData 343481 where
  t0 := Elkies28.K28Q030.datum024.translatedRoot
  t1 := Elkies28.K28Q030.datum025.translatedRoot
  t2 := Elkies28.K28Q030.datum026.translatedRoot
  exponent := Elkies28.K28Q030.datum024.exponent
  root0 := Elkies28.K28Q030.datum024.root
  root1 := Elkies28.K28Q030.datum025.root
  root2 := Elkies28.K28Q030.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29441, by decide⟩ ⟨29442, by decide⟩ ⟨29443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138561) = [(29441, 2), (29442, 2), (29443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum024 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum025 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum026 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum024 (mem147 Elkies28.K28Q030.datum024 hm0) ⟨29441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum025 (mem147 Elkies28.K28Q030.datum025 hm1) ⟨29442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum026 (mem147 Elkies28.K28Q030.datum026 hm2) ⟨29443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138561

namespace Row138562
local instance : Fact (Nat.Prime 343547) := ⟨Elkies28.K28Q030.datum029.prime⟩
noncomputable def split : SplitData 343547 where
  t0 := Elkies28.K28Q030.datum029.translatedRoot
  t1 := Elkies28.K28Q030.datum030.translatedRoot
  t2 := Elkies28.K28Q030.datum031.translatedRoot
  exponent := Elkies28.K28Q030.datum029.exponent
  root0 := Elkies28.K28Q030.datum029.root
  root1 := Elkies28.K28Q030.datum030.root
  root2 := Elkies28.K28Q030.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29446, by decide⟩ ⟨29447, by decide⟩ ⟨29448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138562) = [(29446, 2), (29447, 2), (29448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum029 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum030 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum031 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum029 (mem147 Elkies28.K28Q030.datum029 hm0) ⟨29446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum030 (mem147 Elkies28.K28Q030.datum030 hm1) ⟨29447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum031 (mem147 Elkies28.K28Q030.datum031 hm2) ⟨29448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138562

namespace Row138563
local instance : Fact (Nat.Prime 343601) := ⟨Elkies28.K28Q030.datum035.prime⟩
noncomputable def split : SplitData 343601 where
  t0 := Elkies28.K28Q030.datum035.translatedRoot
  t1 := Elkies28.K28Q030.datum036.translatedRoot
  t2 := Elkies28.K28Q030.datum037.translatedRoot
  exponent := Elkies28.K28Q030.datum035.exponent
  root0 := Elkies28.K28Q030.datum035.root
  root1 := Elkies28.K28Q030.datum036.root
  root2 := Elkies28.K28Q030.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29452, by decide⟩ ⟨29453, by decide⟩ ⟨29454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138563) = [(29452, 2), (29453, 2), (29454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum035 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum036 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum037 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum035 (mem147 Elkies28.K28Q030.datum035 hm0) ⟨29452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum036 (mem147 Elkies28.K28Q030.datum036 hm1) ⟨29453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum037 (mem147 Elkies28.K28Q030.datum037 hm2) ⟨29454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138563

namespace Row138564
local instance : Fact (Nat.Prime 343687) := ⟨Elkies28.K28Q030.datum042.prime⟩
noncomputable def split : SplitData 343687 where
  t0 := Elkies28.K28Q030.datum042.translatedRoot
  t1 := Elkies28.K28Q030.datum043.translatedRoot
  t2 := Elkies28.K28Q030.datum044.translatedRoot
  exponent := Elkies28.K28Q030.datum042.exponent
  root0 := Elkies28.K28Q030.datum042.root
  root1 := Elkies28.K28Q030.datum043.root
  root2 := Elkies28.K28Q030.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29459, by decide⟩ ⟨29460, by decide⟩ ⟨29461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138564) = [(29459, 2), (29460, 2), (29461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum042 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum043 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum044 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum042 (mem147 Elkies28.K28Q030.datum042 hm0) ⟨29459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum043 (mem147 Elkies28.K28Q030.datum043 hm1) ⟨29460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum044 (mem147 Elkies28.K28Q030.datum044 hm2) ⟨29461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138564

namespace Row138565
local instance : Fact (Nat.Prime 343901) := ⟨Elkies28.K28Q030.datum054.prime⟩
noncomputable def split : SplitData 343901 where
  t0 := Elkies28.K28Q030.datum054.translatedRoot
  t1 := Elkies28.K28Q030.datum055.translatedRoot
  t2 := Elkies28.K28Q030.datum056.translatedRoot
  exponent := Elkies28.K28Q030.datum054.exponent
  root0 := Elkies28.K28Q030.datum054.root
  root1 := Elkies28.K28Q030.datum055.root
  root2 := Elkies28.K28Q030.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29471, by decide⟩ ⟨29472, by decide⟩ ⟨29473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138565) = [(29471, 2), (29472, 2), (29473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum054 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum055 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum056 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum054 (mem147 Elkies28.K28Q030.datum054 hm0) ⟨29471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum055 (mem147 Elkies28.K28Q030.datum055 hm1) ⟨29472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum056 (mem147 Elkies28.K28Q030.datum056 hm2) ⟨29473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138565

namespace Row138566
local instance : Fact (Nat.Prime 343913) := ⟨Elkies28.K28Q030.datum057.prime⟩
noncomputable def split : SplitData 343913 where
  t0 := Elkies28.K28Q030.datum057.translatedRoot
  t1 := Elkies28.K28Q030.datum058.translatedRoot
  t2 := Elkies28.K28Q030.datum059.translatedRoot
  exponent := Elkies28.K28Q030.datum057.exponent
  root0 := Elkies28.K28Q030.datum057.root
  root1 := Elkies28.K28Q030.datum058.root
  root2 := Elkies28.K28Q030.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29474, by decide⟩ ⟨29475, by decide⟩ ⟨29476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138566) = [(29474, 2), (29475, 2), (29476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum057 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum058 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum059 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum057 (mem147 Elkies28.K28Q030.datum057 hm0) ⟨29474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum058 (mem147 Elkies28.K28Q030.datum058 hm1) ⟨29475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum059 (mem147 Elkies28.K28Q030.datum059 hm2) ⟨29476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138566

namespace Row138567
local instance : Fact (Nat.Prime 343963) := ⟨Elkies28.K28Q030.datum061.prime⟩
noncomputable def split : SplitData 343963 where
  t0 := Elkies28.K28Q030.datum061.translatedRoot
  t1 := Elkies28.K28Q030.datum062.translatedRoot
  t2 := Elkies28.K28Q030.datum063.translatedRoot
  exponent := Elkies28.K28Q030.datum061.exponent
  root0 := Elkies28.K28Q030.datum061.root
  root1 := Elkies28.K28Q030.datum062.root
  root2 := Elkies28.K28Q030.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29478, by decide⟩ ⟨29479, by decide⟩ ⟨29480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138567) = [(29478, 2), (29479, 2), (29480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum061 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum062 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum063 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum061 (mem147 Elkies28.K28Q030.datum061 hm0) ⟨29478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum062 (mem147 Elkies28.K28Q030.datum062 hm1) ⟨29479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum063 (mem147 Elkies28.K28Q030.datum063 hm2) ⟨29480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138567

namespace Row138568
local instance : Fact (Nat.Prime 343997) := ⟨Elkies28.K28Q030.datum064.prime⟩
noncomputable def split : SplitData 343997 where
  t0 := Elkies28.K28Q030.datum064.translatedRoot
  t1 := Elkies28.K28Q030.datum065.translatedRoot
  t2 := Elkies28.K28Q030.datum066.translatedRoot
  exponent := Elkies28.K28Q030.datum064.exponent
  root0 := Elkies28.K28Q030.datum064.root
  root1 := Elkies28.K28Q030.datum065.root
  root2 := Elkies28.K28Q030.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29481, by decide⟩ ⟨29482, by decide⟩ ⟨29483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138568) = [(29481, 2), (29482, 2), (29483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum065 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum066 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum064 (mem147 Elkies28.K28Q030.datum064 hm0) ⟨29481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum065 (mem147 Elkies28.K28Q030.datum065 hm1) ⟨29482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum066 (mem147 Elkies28.K28Q030.datum066 hm2) ⟨29483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138568

namespace Row138569
local instance : Fact (Nat.Prime 344039) := ⟨Elkies28.K28Q030.datum069.prime⟩
noncomputable def split : SplitData 344039 where
  t0 := Elkies28.K28Q030.datum069.translatedRoot
  t1 := Elkies28.K28Q030.datum070.translatedRoot
  t2 := Elkies28.K28Q030.datum071.translatedRoot
  exponent := Elkies28.K28Q030.datum069.exponent
  root0 := Elkies28.K28Q030.datum069.root
  root1 := Elkies28.K28Q030.datum070.root
  root2 := Elkies28.K28Q030.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29486, by decide⟩ ⟨29487, by decide⟩ ⟨29488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138569) = [(29486, 2), (29487, 2), (29488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum069 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum070 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum071 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum069 (mem147 Elkies28.K28Q030.datum069 hm0) ⟨29486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum070 (mem147 Elkies28.K28Q030.datum070 hm1) ⟨29487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum071 (mem147 Elkies28.K28Q030.datum071 hm2) ⟨29488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138569

namespace Row138570
local instance : Fact (Nat.Prime 344167) := ⟨Elkies28.K28Q030.datum076.prime⟩
noncomputable def split : SplitData 344167 where
  t0 := Elkies28.K28Q030.datum076.translatedRoot
  t1 := Elkies28.K28Q030.datum077.translatedRoot
  t2 := Elkies28.K28Q030.datum078.translatedRoot
  exponent := Elkies28.K28Q030.datum076.exponent
  root0 := Elkies28.K28Q030.datum076.root
  root1 := Elkies28.K28Q030.datum077.root
  root2 := Elkies28.K28Q030.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29493, by decide⟩ ⟨29494, by decide⟩ ⟨29495, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138570) = [(29493, 2), (29494, 2), (29495, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum076 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum077 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum078 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum076 (mem147 Elkies28.K28Q030.datum076 hm0) ⟨29493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum077 (mem147 Elkies28.K28Q030.datum077 hm1) ⟨29494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum078 (mem147 Elkies28.K28Q030.datum078 hm2) ⟨29495, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138570

namespace Row138571
local instance : Fact (Nat.Prime 344177) := ⟨Elkies28.K28Q030.datum081.prime⟩
noncomputable def split : SplitData 344177 where
  t0 := Elkies28.K28Q030.datum081.translatedRoot
  t1 := Elkies28.K28Q030.datum082.translatedRoot
  t2 := Elkies28.K28Q030.datum083.translatedRoot
  exponent := Elkies28.K28Q030.datum081.exponent
  root0 := Elkies28.K28Q030.datum081.root
  root1 := Elkies28.K28Q030.datum082.root
  root2 := Elkies28.K28Q030.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29498, by decide⟩ ⟨29499, by decide⟩ ⟨29500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138571) = [(29498, 2), (29499, 2), (29500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum081 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum082 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum083 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum081 (mem147 Elkies28.K28Q030.datum081 hm0) ⟨29498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum082 (mem147 Elkies28.K28Q030.datum082 hm1) ⟨29499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum083 (mem147 Elkies28.K28Q030.datum083 hm2) ⟨29500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138571

namespace Row138572
local instance : Fact (Nat.Prime 344243) := ⟨Elkies28.K28Q030.datum088.prime⟩
noncomputable def split : SplitData 344243 where
  t0 := Elkies28.K28Q030.datum088.translatedRoot
  t1 := Elkies28.K28Q030.datum089.translatedRoot
  t2 := Elkies28.K28Q030.datum090.translatedRoot
  exponent := Elkies28.K28Q030.datum088.exponent
  root0 := Elkies28.K28Q030.datum088.root
  root1 := Elkies28.K28Q030.datum089.root
  root2 := Elkies28.K28Q030.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29505, by decide⟩ ⟨29506, by decide⟩ ⟨29507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138572) = [(29505, 2), (29506, 2), (29507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum088 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum089 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum090 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum088 (mem147 Elkies28.K28Q030.datum088 hm0) ⟨29505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum089 (mem147 Elkies28.K28Q030.datum089 hm1) ⟨29506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum090 (mem147 Elkies28.K28Q030.datum090 hm2) ⟨29507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138572

namespace Row138573
local instance : Fact (Nat.Prime 344263) := ⟨Elkies28.K28Q030.datum093.prime⟩
noncomputable def split : SplitData 344263 where
  t0 := Elkies28.K28Q030.datum093.translatedRoot
  t1 := Elkies28.K28Q030.datum094.translatedRoot
  t2 := Elkies28.K28Q030.datum095.translatedRoot
  exponent := Elkies28.K28Q030.datum093.exponent
  root0 := Elkies28.K28Q030.datum093.root
  root1 := Elkies28.K28Q030.datum094.root
  root2 := Elkies28.K28Q030.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29510, by decide⟩ ⟨29511, by decide⟩ ⟨29512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138573) = [(29510, 2), (29511, 2), (29512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum093 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum094 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum095 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum093 (mem147 Elkies28.K28Q030.datum093 hm0) ⟨29510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum094 (mem147 Elkies28.K28Q030.datum094 hm1) ⟨29511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum095 (mem147 Elkies28.K28Q030.datum095 hm2) ⟨29512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138573

namespace Row138574
local instance : Fact (Nat.Prime 344293) := ⟨Elkies28.K28Q030.datum096.prime⟩
noncomputable def split : SplitData 344293 where
  t0 := Elkies28.K28Q030.datum096.translatedRoot
  t1 := Elkies28.K28Q030.datum097.translatedRoot
  t2 := Elkies28.K28Q030.datum098.translatedRoot
  exponent := Elkies28.K28Q030.datum096.exponent
  root0 := Elkies28.K28Q030.datum096.root
  root1 := Elkies28.K28Q030.datum097.root
  root2 := Elkies28.K28Q030.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29513, by decide⟩ ⟨29514, by decide⟩ ⟨29515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138574) = [(29513, 2), (29514, 2), (29515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum096 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum097 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum098 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum096 (mem147 Elkies28.K28Q030.datum096 hm0) ⟨29513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum097 (mem147 Elkies28.K28Q030.datum097 hm1) ⟨29514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum098 (mem147 Elkies28.K28Q030.datum098 hm2) ⟨29515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138574

namespace Row138575
local instance : Fact (Nat.Prime 344327) := ⟨Elkies28.K28Q030.datum099.prime⟩
noncomputable def split : SplitData 344327 where
  t0 := Elkies28.K28Q030.datum099.translatedRoot
  t1 := Elkies28.K28Q030.datum100.translatedRoot
  t2 := Elkies28.K28Q030.datum101.translatedRoot
  exponent := Elkies28.K28Q030.datum099.exponent
  root0 := Elkies28.K28Q030.datum099.root
  root1 := Elkies28.K28Q030.datum100.root
  root2 := Elkies28.K28Q030.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29516, by decide⟩ ⟨29517, by decide⟩ ⟨29518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138575) = [(29516, 2), (29517, 2), (29518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum099 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum100 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum101 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum099 (mem147 Elkies28.K28Q030.datum099 hm0) ⟨29516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum100 (mem147 Elkies28.K28Q030.datum100 hm1) ⟨29517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum101 (mem147 Elkies28.K28Q030.datum101 hm2) ⟨29518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138575

namespace Row138576
local instance : Fact (Nat.Prime 344497) := ⟨Elkies28.K28Q030.datum108.prime⟩
noncomputable def split : SplitData 344497 where
  t0 := Elkies28.K28Q030.datum108.translatedRoot
  t1 := Elkies28.K28Q030.datum109.translatedRoot
  t2 := Elkies28.K28Q030.datum110.translatedRoot
  exponent := Elkies28.K28Q030.datum108.exponent
  root0 := Elkies28.K28Q030.datum108.root
  root1 := Elkies28.K28Q030.datum109.root
  root2 := Elkies28.K28Q030.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29525, by decide⟩ ⟨29526, by decide⟩ ⟨29527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138576) = [(29525, 2), (29526, 2), (29527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum108 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum109 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum110 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum108 (mem147 Elkies28.K28Q030.datum108 hm0) ⟨29525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum109 (mem147 Elkies28.K28Q030.datum109 hm1) ⟨29526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum110 (mem147 Elkies28.K28Q030.datum110 hm2) ⟨29527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138576

namespace Row138577
local instance : Fact (Nat.Prime 344693) := ⟨Elkies28.K28Q030.datum120.prime⟩
noncomputable def split : SplitData 344693 where
  t0 := Elkies28.K28Q030.datum120.translatedRoot
  t1 := Elkies28.K28Q030.datum121.translatedRoot
  t2 := Elkies28.K28Q030.datum122.translatedRoot
  exponent := Elkies28.K28Q030.datum120.exponent
  root0 := Elkies28.K28Q030.datum120.root
  root1 := Elkies28.K28Q030.datum121.root
  root2 := Elkies28.K28Q030.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29537, by decide⟩ ⟨29538, by decide⟩ ⟨29539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138577) = [(29537, 2), (29538, 2), (29539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum120 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum121 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum122 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum120 (mem147 Elkies28.K28Q030.datum120 hm0) ⟨29537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum121 (mem147 Elkies28.K28Q030.datum121 hm1) ⟨29538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum122 (mem147 Elkies28.K28Q030.datum122 hm2) ⟨29539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138577

namespace Row138578
local instance : Fact (Nat.Prime 344843) := ⟨Elkies28.K28Q030.datum131.prime⟩
noncomputable def split : SplitData 344843 where
  t0 := Elkies28.K28Q030.datum131.translatedRoot
  t1 := Elkies28.K28Q030.datum132.translatedRoot
  t2 := Elkies28.K28Q030.datum133.translatedRoot
  exponent := Elkies28.K28Q030.datum131.exponent
  root0 := Elkies28.K28Q030.datum131.root
  root1 := Elkies28.K28Q030.datum132.root
  root2 := Elkies28.K28Q030.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29548, by decide⟩ ⟨29549, by decide⟩ ⟨29550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138578) = [(29548, 2), (29549, 2), (29550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum131 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum132 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum133 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum131 (mem147 Elkies28.K28Q030.datum131 hm0) ⟨29548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum132 (mem147 Elkies28.K28Q030.datum132 hm1) ⟨29549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum133 (mem147 Elkies28.K28Q030.datum133 hm2) ⟨29550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138578

namespace Row138579
local instance : Fact (Nat.Prime 344941) := ⟨Elkies28.K28Q030.datum140.prime⟩
noncomputable def split : SplitData 344941 where
  t0 := Elkies28.K28Q030.datum140.translatedRoot
  t1 := Elkies28.K28Q030.datum141.translatedRoot
  t2 := Elkies28.K28Q030.datum142.translatedRoot
  exponent := Elkies28.K28Q030.datum140.exponent
  root0 := Elkies28.K28Q030.datum140.root
  root1 := Elkies28.K28Q030.datum141.root
  root2 := Elkies28.K28Q030.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29557, by decide⟩ ⟨29558, by decide⟩ ⟨29559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138579) = [(29557, 2), (29558, 2), (29559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum140 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum141 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum142 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum140 (mem147 Elkies28.K28Q030.datum140 hm0) ⟨29557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum141 (mem147 Elkies28.K28Q030.datum141 hm1) ⟨29558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum142 (mem147 Elkies28.K28Q030.datum142 hm2) ⟨29559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138579

namespace Row138580
local instance : Fact (Nat.Prime 345017) := ⟨Elkies28.K28Q030.datum147.prime⟩
noncomputable def split : SplitData 345017 where
  t0 := Elkies28.K28Q030.datum147.translatedRoot
  t1 := Elkies28.K28Q030.datum148.translatedRoot
  t2 := Elkies28.K28Q030.datum149.translatedRoot
  exponent := Elkies28.K28Q030.datum147.exponent
  root0 := Elkies28.K28Q030.datum147.root
  root1 := Elkies28.K28Q030.datum148.root
  root2 := Elkies28.K28Q030.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29564, by decide⟩ ⟨29565, by decide⟩ ⟨29566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138580) = [(29564, 2), (29565, 2), (29566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum147 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum148 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum149 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum147 (mem147 Elkies28.K28Q030.datum147 hm0) ⟨29564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum148 (mem147 Elkies28.K28Q030.datum148 hm1) ⟨29565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum149 (mem147 Elkies28.K28Q030.datum149 hm2) ⟨29566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138580

namespace Row138581
local instance : Fact (Nat.Prime 345181) := ⟨Elkies28.K28Q030.datum156.prime⟩
noncomputable def split : SplitData 345181 where
  t0 := Elkies28.K28Q030.datum156.translatedRoot
  t1 := Elkies28.K28Q030.datum157.translatedRoot
  t2 := Elkies28.K28Q030.datum158.translatedRoot
  exponent := Elkies28.K28Q030.datum156.exponent
  root0 := Elkies28.K28Q030.datum156.root
  root1 := Elkies28.K28Q030.datum157.root
  root2 := Elkies28.K28Q030.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29573, by decide⟩ ⟨29574, by decide⟩ ⟨29575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138581) = [(29573, 2), (29574, 2), (29575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum156 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum157 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum158 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum156 (mem147 Elkies28.K28Q030.datum156 hm0) ⟨29573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum157 (mem147 Elkies28.K28Q030.datum157 hm1) ⟨29574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum158 (mem147 Elkies28.K28Q030.datum158 hm2) ⟨29575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138581

namespace Row138582
local instance : Fact (Nat.Prime 345379) := ⟨Elkies28.K28Q030.datum165.prime⟩
noncomputable def split : SplitData 345379 where
  t0 := Elkies28.K28Q030.datum165.translatedRoot
  t1 := Elkies28.K28Q030.datum166.translatedRoot
  t2 := Elkies28.K28Q030.datum167.translatedRoot
  exponent := Elkies28.K28Q030.datum165.exponent
  root0 := Elkies28.K28Q030.datum165.root
  root1 := Elkies28.K28Q030.datum166.root
  root2 := Elkies28.K28Q030.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29582, by decide⟩ ⟨29583, by decide⟩ ⟨29584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138582) = [(29582, 2), (29583, 2), (29584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum165 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum167 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum165 (mem147 Elkies28.K28Q030.datum165 hm0) ⟨29582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum166 (mem147 Elkies28.K28Q030.datum166 hm1) ⟨29583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum167 (mem147 Elkies28.K28Q030.datum167 hm2) ⟨29584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138582

namespace Row138583
local instance : Fact (Nat.Prime 345461) := ⟨Elkies28.K28Q030.datum169.prime⟩
noncomputable def split : SplitData 345461 where
  t0 := Elkies28.K28Q030.datum169.translatedRoot
  t1 := Elkies28.K28Q030.datum170.translatedRoot
  t2 := Elkies28.K28Q030.datum171.translatedRoot
  exponent := Elkies28.K28Q030.datum169.exponent
  root0 := Elkies28.K28Q030.datum169.root
  root1 := Elkies28.K28Q030.datum170.root
  root2 := Elkies28.K28Q030.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29586, by decide⟩ ⟨29587, by decide⟩ ⟨29588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138583) = [(29586, 2), (29587, 2), (29588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum169 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum170 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum171 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum169 (mem147 Elkies28.K28Q030.datum169 hm0) ⟨29586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum170 (mem147 Elkies28.K28Q030.datum170 hm1) ⟨29587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum171 (mem147 Elkies28.K28Q030.datum171 hm2) ⟨29588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138583

namespace Row138584
local instance : Fact (Nat.Prime 345479) := ⟨Elkies28.K28Q030.datum174.prime⟩
noncomputable def split : SplitData 345479 where
  t0 := Elkies28.K28Q030.datum174.translatedRoot
  t1 := Elkies28.K28Q030.datum175.translatedRoot
  t2 := Elkies28.K28Q030.datum176.translatedRoot
  exponent := Elkies28.K28Q030.datum174.exponent
  root0 := Elkies28.K28Q030.datum174.root
  root1 := Elkies28.K28Q030.datum175.root
  root2 := Elkies28.K28Q030.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29591, by decide⟩ ⟨29592, by decide⟩ ⟨29593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138584) = [(29591, 2), (29592, 2), (29593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum174 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum175 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum176 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum174 (mem147 Elkies28.K28Q030.datum174 hm0) ⟨29591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum175 (mem147 Elkies28.K28Q030.datum175 hm1) ⟨29592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum176 (mem147 Elkies28.K28Q030.datum176 hm2) ⟨29593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138584

namespace Row138585
local instance : Fact (Nat.Prime 345581) := ⟨Elkies28.K28Q030.datum181.prime⟩
noncomputable def split : SplitData 345581 where
  t0 := Elkies28.K28Q030.datum181.translatedRoot
  t1 := Elkies28.K28Q030.datum182.translatedRoot
  t2 := Elkies28.K28Q030.datum183.translatedRoot
  exponent := Elkies28.K28Q030.datum181.exponent
  root0 := Elkies28.K28Q030.datum181.root
  root1 := Elkies28.K28Q030.datum182.root
  root2 := Elkies28.K28Q030.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29598, by decide⟩ ⟨29599, by decide⟩ ⟨29600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138585) = [(29598, 2), (29599, 2), (29600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum181 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum182 ∈ Elkies28.K28C147.rawData := by simp [Elkies28.K28C147.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum183 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum181 (mem147 Elkies28.K28Q030.datum181 hm0) ⟨29598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum182 (mem147 Elkies28.K28Q030.datum182 hm1) ⟨29599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum183 (mem148 Elkies28.K28Q030.datum183 hm2) ⟨29600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138585

namespace Row138586
local instance : Fact (Nat.Prime 345601) := ⟨Elkies28.K28Q030.datum184.prime⟩
noncomputable def split : SplitData 345601 where
  t0 := Elkies28.K28Q030.datum184.translatedRoot
  t1 := Elkies28.K28Q030.datum185.translatedRoot
  t2 := Elkies28.K28Q030.datum186.translatedRoot
  exponent := Elkies28.K28Q030.datum184.exponent
  root0 := Elkies28.K28Q030.datum184.root
  root1 := Elkies28.K28Q030.datum185.root
  root2 := Elkies28.K28Q030.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29601, by decide⟩ ⟨29602, by decide⟩ ⟨29603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138586) = [(29601, 2), (29602, 2), (29603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum184 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum185 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum186 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum184 (mem148 Elkies28.K28Q030.datum184 hm0) ⟨29601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum185 (mem148 Elkies28.K28Q030.datum185 hm1) ⟨29602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum186 (mem148 Elkies28.K28Q030.datum186 hm2) ⟨29603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138586

namespace Row138587
local instance : Fact (Nat.Prime 345607) := ⟨Elkies28.K28Q030.datum187.prime⟩
noncomputable def split : SplitData 345607 where
  t0 := Elkies28.K28Q030.datum187.translatedRoot
  t1 := Elkies28.K28Q030.datum188.translatedRoot
  t2 := Elkies28.K28Q030.datum189.translatedRoot
  exponent := Elkies28.K28Q030.datum187.exponent
  root0 := Elkies28.K28Q030.datum187.root
  root1 := Elkies28.K28Q030.datum188.root
  root2 := Elkies28.K28Q030.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29604, by decide⟩ ⟨29605, by decide⟩ ⟨29606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138587) = [(29604, 2), (29605, 2), (29606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum187 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum188 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum189 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum187 (mem148 Elkies28.K28Q030.datum187 hm0) ⟨29604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum188 (mem148 Elkies28.K28Q030.datum188 hm1) ⟨29605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum189 (mem148 Elkies28.K28Q030.datum189 hm2) ⟨29606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138587

namespace Row138588
local instance : Fact (Nat.Prime 345659) := ⟨Elkies28.K28Q030.datum190.prime⟩
noncomputable def split : SplitData 345659 where
  t0 := Elkies28.K28Q030.datum190.translatedRoot
  t1 := Elkies28.K28Q030.datum191.translatedRoot
  t2 := Elkies28.K28Q030.datum192.translatedRoot
  exponent := Elkies28.K28Q030.datum190.exponent
  root0 := Elkies28.K28Q030.datum190.root
  root1 := Elkies28.K28Q030.datum191.root
  root2 := Elkies28.K28Q030.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29607, by decide⟩ ⟨29608, by decide⟩ ⟨29609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138588) = [(29607, 2), (29608, 2), (29609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum190 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum191 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum192 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum190 (mem148 Elkies28.K28Q030.datum190 hm0) ⟨29607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum191 (mem148 Elkies28.K28Q030.datum191 hm1) ⟨29608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum192 (mem148 Elkies28.K28Q030.datum192 hm2) ⟨29609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138588

namespace Row138589
local instance : Fact (Nat.Prime 345701) := ⟨Elkies28.K28Q030.datum195.prime⟩
noncomputable def split : SplitData 345701 where
  t0 := Elkies28.K28Q030.datum195.translatedRoot
  t1 := Elkies28.K28Q030.datum196.translatedRoot
  t2 := Elkies28.K28Q030.datum197.translatedRoot
  exponent := Elkies28.K28Q030.datum195.exponent
  root0 := Elkies28.K28Q030.datum195.root
  root1 := Elkies28.K28Q030.datum196.root
  root2 := Elkies28.K28Q030.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29612, by decide⟩ ⟨29613, by decide⟩ ⟨29614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138589) = [(29612, 2), (29613, 2), (29614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum195 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum196 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum197 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum195 (mem148 Elkies28.K28Q030.datum195 hm0) ⟨29612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum196 (mem148 Elkies28.K28Q030.datum196 hm1) ⟨29613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum197 (mem148 Elkies28.K28Q030.datum197 hm2) ⟨29614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138589

namespace Row138590
local instance : Fact (Nat.Prime 345727) := ⟨Elkies28.K28Q030.datum199.prime⟩
noncomputable def split : SplitData 345727 where
  t0 := Elkies28.K28Q030.datum199.translatedRoot
  t1 := Elkies28.K28Q030.datum200.translatedRoot
  t2 := Elkies28.K28Q030.datum201.translatedRoot
  exponent := Elkies28.K28Q030.datum199.exponent
  root0 := Elkies28.K28Q030.datum199.root
  root1 := Elkies28.K28Q030.datum200.root
  root2 := Elkies28.K28Q030.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29616, by decide⟩ ⟨29617, by decide⟩ ⟨29618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138590) = [(29616, 2), (29617, 2), (29618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum199 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum200 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum201 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum199 (mem148 Elkies28.K28Q030.datum199 hm0) ⟨29616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum200 (mem148 Elkies28.K28Q030.datum200 hm1) ⟨29617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum201 (mem148 Elkies28.K28Q030.datum201 hm2) ⟨29618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138590

namespace Row138591
local instance : Fact (Nat.Prime 345769) := ⟨Elkies28.K28Q030.datum205.prime⟩
noncomputable def split : SplitData 345769 where
  t0 := Elkies28.K28Q030.datum205.translatedRoot
  t1 := Elkies28.K28Q030.datum206.translatedRoot
  t2 := Elkies28.K28Q030.datum207.translatedRoot
  exponent := Elkies28.K28Q030.datum205.exponent
  root0 := Elkies28.K28Q030.datum205.root
  root1 := Elkies28.K28Q030.datum206.root
  root2 := Elkies28.K28Q030.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29622, by decide⟩ ⟨29623, by decide⟩ ⟨29624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138591) = [(29622, 2), (29623, 2), (29624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum205 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum206 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum207 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum205 (mem148 Elkies28.K28Q030.datum205 hm0) ⟨29622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum206 (mem148 Elkies28.K28Q030.datum206 hm1) ⟨29623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum207 (mem148 Elkies28.K28Q030.datum207 hm2) ⟨29624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138591

namespace Row138592
local instance : Fact (Nat.Prime 345881) := ⟨Elkies28.K28Q030.datum212.prime⟩
noncomputable def split : SplitData 345881 where
  t0 := Elkies28.K28Q030.datum212.translatedRoot
  t1 := Elkies28.K28Q030.datum213.translatedRoot
  t2 := Elkies28.K28Q030.datum214.translatedRoot
  exponent := Elkies28.K28Q030.datum212.exponent
  root0 := Elkies28.K28Q030.datum212.root
  root1 := Elkies28.K28Q030.datum213.root
  root2 := Elkies28.K28Q030.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29629, by decide⟩ ⟨29630, by decide⟩ ⟨29631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138592) = [(29629, 2), (29630, 2), (29631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum212 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum213 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum214 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum212 (mem148 Elkies28.K28Q030.datum212 hm0) ⟨29629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum213 (mem148 Elkies28.K28Q030.datum213 hm1) ⟨29630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum214 (mem148 Elkies28.K28Q030.datum214 hm2) ⟨29631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138592

namespace Row138593
local instance : Fact (Nat.Prime 345887) := ⟨Elkies28.K28Q030.datum215.prime⟩
noncomputable def split : SplitData 345887 where
  t0 := Elkies28.K28Q030.datum215.translatedRoot
  t1 := Elkies28.K28Q030.datum216.translatedRoot
  t2 := Elkies28.K28Q030.datum217.translatedRoot
  exponent := Elkies28.K28Q030.datum215.exponent
  root0 := Elkies28.K28Q030.datum215.root
  root1 := Elkies28.K28Q030.datum216.root
  root2 := Elkies28.K28Q030.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29632, by decide⟩ ⟨29633, by decide⟩ ⟨29634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138593) = [(29632, 2), (29633, 2), (29634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum215 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum216 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum217 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum215 (mem148 Elkies28.K28Q030.datum215 hm0) ⟨29632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum216 (mem148 Elkies28.K28Q030.datum216 hm1) ⟨29633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum217 (mem148 Elkies28.K28Q030.datum217 hm2) ⟨29634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138593

namespace Row138594
local instance : Fact (Nat.Prime 346051) := ⟨Elkies28.K28Q030.datum222.prime⟩
noncomputable def split : SplitData 346051 where
  t0 := Elkies28.K28Q030.datum222.translatedRoot
  t1 := Elkies28.K28Q030.datum223.translatedRoot
  t2 := Elkies28.K28Q030.datum224.translatedRoot
  exponent := Elkies28.K28Q030.datum222.exponent
  root0 := Elkies28.K28Q030.datum222.root
  root1 := Elkies28.K28Q030.datum223.root
  root2 := Elkies28.K28Q030.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29639, by decide⟩ ⟨29640, by decide⟩ ⟨29641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138594) = [(29639, 2), (29640, 2), (29641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum222 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum223 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum224 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum222 (mem148 Elkies28.K28Q030.datum222 hm0) ⟨29639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum223 (mem148 Elkies28.K28Q030.datum223 hm1) ⟨29640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum224 (mem148 Elkies28.K28Q030.datum224 hm2) ⟨29641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138594

namespace Row138595
local instance : Fact (Nat.Prime 346187) := ⟨Elkies28.K28Q030.datum232.prime⟩
noncomputable def split : SplitData 346187 where
  t0 := Elkies28.K28Q030.datum232.translatedRoot
  t1 := Elkies28.K28Q030.datum233.translatedRoot
  t2 := Elkies28.K28Q030.datum234.translatedRoot
  exponent := Elkies28.K28Q030.datum232.exponent
  root0 := Elkies28.K28Q030.datum232.root
  root1 := Elkies28.K28Q030.datum233.root
  root2 := Elkies28.K28Q030.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29649, by decide⟩ ⟨29650, by decide⟩ ⟨29651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138595) = [(29649, 2), (29650, 2), (29651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum232 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum233 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum234 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum232 (mem148 Elkies28.K28Q030.datum232 hm0) ⟨29649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum233 (mem148 Elkies28.K28Q030.datum233 hm1) ⟨29650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum234 (mem148 Elkies28.K28Q030.datum234 hm2) ⟨29651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138595

namespace Row138596
local instance : Fact (Nat.Prime 346349) := ⟨Elkies28.K28Q030.datum244.prime⟩
noncomputable def split : SplitData 346349 where
  t0 := Elkies28.K28Q030.datum244.translatedRoot
  t1 := Elkies28.K28Q030.datum245.translatedRoot
  t2 := Elkies28.K28Q030.datum246.translatedRoot
  exponent := Elkies28.K28Q030.datum244.exponent
  root0 := Elkies28.K28Q030.datum244.root
  root1 := Elkies28.K28Q030.datum245.root
  root2 := Elkies28.K28Q030.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29661, by decide⟩ ⟨29662, by decide⟩ ⟨29663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138596) = [(29661, 2), (29662, 2), (29663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum244 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum245 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum246 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum244 (mem148 Elkies28.K28Q030.datum244 hm0) ⟨29661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum245 (mem148 Elkies28.K28Q030.datum245 hm1) ⟨29662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum246 (mem148 Elkies28.K28Q030.datum246 hm2) ⟨29663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138596

namespace Row138597
local instance : Fact (Nat.Prime 346417) := ⟨Elkies28.K28Q030.datum252.prime⟩
noncomputable def split : SplitData 346417 where
  t0 := Elkies28.K28Q030.datum252.translatedRoot
  t1 := Elkies28.K28Q030.datum253.translatedRoot
  t2 := Elkies28.K28Q030.datum254.translatedRoot
  exponent := Elkies28.K28Q030.datum252.exponent
  root0 := Elkies28.K28Q030.datum252.root
  root1 := Elkies28.K28Q030.datum253.root
  root2 := Elkies28.K28Q030.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29669, by decide⟩ ⟨29670, by decide⟩ ⟨29671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138597) = [(29669, 2), (29670, 2), (29671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum252 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum253 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum254 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum252 (mem148 Elkies28.K28Q030.datum252 hm0) ⟨29669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum253 (mem148 Elkies28.K28Q030.datum253 hm1) ⟨29670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum254 (mem148 Elkies28.K28Q030.datum254 hm2) ⟨29671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138597

namespace Row138598
local instance : Fact (Nat.Prime 346469) := ⟨Elkies28.K28Q030.datum258.prime⟩
noncomputable def split : SplitData 346469 where
  t0 := Elkies28.K28Q030.datum258.translatedRoot
  t1 := Elkies28.K28Q030.datum259.translatedRoot
  t2 := Elkies28.K28Q030.datum260.translatedRoot
  exponent := Elkies28.K28Q030.datum258.exponent
  root0 := Elkies28.K28Q030.datum258.root
  root1 := Elkies28.K28Q030.datum259.root
  root2 := Elkies28.K28Q030.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29675, by decide⟩ ⟨29676, by decide⟩ ⟨29677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138598) = [(29675, 2), (29676, 2), (29677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum258 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum259 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum260 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum258 (mem148 Elkies28.K28Q030.datum258 hm0) ⟨29675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum259 (mem148 Elkies28.K28Q030.datum259 hm1) ⟨29676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum260 (mem148 Elkies28.K28Q030.datum260 hm2) ⟨29677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138598

namespace Row138599
local instance : Fact (Nat.Prime 346553) := ⟨Elkies28.K28Q030.datum263.prime⟩
noncomputable def split : SplitData 346553 where
  t0 := Elkies28.K28Q030.datum263.translatedRoot
  t1 := Elkies28.K28Q030.datum264.translatedRoot
  t2 := Elkies28.K28Q030.datum265.translatedRoot
  exponent := Elkies28.K28Q030.datum263.exponent
  root0 := Elkies28.K28Q030.datum263.root
  root1 := Elkies28.K28Q030.datum264.root
  root2 := Elkies28.K28Q030.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29680, by decide⟩ ⟨29681, by decide⟩ ⟨29682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138599) = [(29680, 2), (29681, 2), (29682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum263 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum264 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum265 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum263 (mem148 Elkies28.K28Q030.datum263 hm0) ⟨29680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum264 (mem148 Elkies28.K28Q030.datum264 hm1) ⟨29681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum265 (mem148 Elkies28.K28Q030.datum265 hm2) ⟨29682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138599

namespace Row138600
local instance : Fact (Nat.Prime 346559) := ⟨Elkies28.K28Q030.datum266.prime⟩
noncomputable def split : SplitData 346559 where
  t0 := Elkies28.K28Q030.datum266.translatedRoot
  t1 := Elkies28.K28Q030.datum267.translatedRoot
  t2 := Elkies28.K28Q030.datum268.translatedRoot
  exponent := Elkies28.K28Q030.datum266.exponent
  root0 := Elkies28.K28Q030.datum266.root
  root1 := Elkies28.K28Q030.datum267.root
  root2 := Elkies28.K28Q030.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29683, by decide⟩ ⟨29684, by decide⟩ ⟨29685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138600) = [(29683, 2), (29684, 2), (29685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum266 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum267 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum268 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum266 (mem148 Elkies28.K28Q030.datum266 hm0) ⟨29683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum267 (mem148 Elkies28.K28Q030.datum267 hm1) ⟨29684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum268 (mem148 Elkies28.K28Q030.datum268 hm2) ⟨29685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138600

namespace Row138601
local instance : Fact (Nat.Prime 346589) := ⟨Elkies28.K28Q030.datum270.prime⟩
noncomputable def split : SplitData 346589 where
  t0 := Elkies28.K28Q030.datum270.translatedRoot
  t1 := Elkies28.K28Q030.datum271.translatedRoot
  t2 := Elkies28.K28Q030.datum272.translatedRoot
  exponent := Elkies28.K28Q030.datum270.exponent
  root0 := Elkies28.K28Q030.datum270.root
  root1 := Elkies28.K28Q030.datum271.root
  root2 := Elkies28.K28Q030.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29687, by decide⟩ ⟨29688, by decide⟩ ⟨29689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138601) = [(29687, 2), (29688, 2), (29689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum270 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum271 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum272 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum270 (mem148 Elkies28.K28Q030.datum270 hm0) ⟨29687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum271 (mem148 Elkies28.K28Q030.datum271 hm1) ⟨29688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum272 (mem148 Elkies28.K28Q030.datum272 hm2) ⟨29689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138601

namespace Row138602
local instance : Fact (Nat.Prime 346793) := ⟨Elkies28.K28Q030.datum282.prime⟩
noncomputable def split : SplitData 346793 where
  t0 := Elkies28.K28Q030.datum282.translatedRoot
  t1 := Elkies28.K28Q030.datum283.translatedRoot
  t2 := Elkies28.K28Q030.datum284.translatedRoot
  exponent := Elkies28.K28Q030.datum282.exponent
  root0 := Elkies28.K28Q030.datum282.root
  root1 := Elkies28.K28Q030.datum283.root
  root2 := Elkies28.K28Q030.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29699, by decide⟩ ⟨29700, by decide⟩ ⟨29701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138602) = [(29699, 2), (29700, 2), (29701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum282 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum283 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum284 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum282 (mem148 Elkies28.K28Q030.datum282 hm0) ⟨29699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum283 (mem148 Elkies28.K28Q030.datum283 hm1) ⟨29700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum284 (mem148 Elkies28.K28Q030.datum284 hm2) ⟨29701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138602

namespace Row138603
local instance : Fact (Nat.Prime 346903) := ⟨Elkies28.K28Q030.datum289.prime⟩
noncomputable def split : SplitData 346903 where
  t0 := Elkies28.K28Q030.datum289.translatedRoot
  t1 := Elkies28.K28Q030.datum290.translatedRoot
  t2 := Elkies28.K28Q030.datum291.translatedRoot
  exponent := Elkies28.K28Q030.datum289.exponent
  root0 := Elkies28.K28Q030.datum289.root
  root1 := Elkies28.K28Q030.datum290.root
  root2 := Elkies28.K28Q030.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29706, by decide⟩ ⟨29707, by decide⟩ ⟨29708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138603) = [(29706, 2), (29707, 2), (29708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum289 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum290 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum291 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum289 (mem148 Elkies28.K28Q030.datum289 hm0) ⟨29706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum290 (mem148 Elkies28.K28Q030.datum290 hm1) ⟨29707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum291 (mem148 Elkies28.K28Q030.datum291 hm2) ⟨29708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138603

namespace Row138604
local instance : Fact (Nat.Prime 346963) := ⟨Elkies28.K28Q030.datum295.prime⟩
noncomputable def split : SplitData 346963 where
  t0 := Elkies28.K28Q030.datum295.translatedRoot
  t1 := Elkies28.K28Q030.datum296.translatedRoot
  t2 := Elkies28.K28Q030.datum297.translatedRoot
  exponent := Elkies28.K28Q030.datum295.exponent
  root0 := Elkies28.K28Q030.datum295.root
  root1 := Elkies28.K28Q030.datum296.root
  root2 := Elkies28.K28Q030.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29712, by decide⟩ ⟨29713, by decide⟩ ⟨29714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138604) = [(29712, 2), (29713, 2), (29714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum295 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum296 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum297 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum295 (mem148 Elkies28.K28Q030.datum295 hm0) ⟨29712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum296 (mem148 Elkies28.K28Q030.datum296 hm1) ⟨29713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum297 (mem148 Elkies28.K28Q030.datum297 hm2) ⟨29714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138604

namespace Row138605
local instance : Fact (Nat.Prime 347299) := ⟨Elkies28.K28Q030.datum316.prime⟩
noncomputable def split : SplitData 347299 where
  t0 := Elkies28.K28Q030.datum316.translatedRoot
  t1 := Elkies28.K28Q030.datum317.translatedRoot
  t2 := Elkies28.K28Q030.datum318.translatedRoot
  exponent := Elkies28.K28Q030.datum316.exponent
  root0 := Elkies28.K28Q030.datum316.root
  root1 := Elkies28.K28Q030.datum317.root
  root2 := Elkies28.K28Q030.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29733, by decide⟩ ⟨29734, by decide⟩ ⟨29735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138605) = [(29733, 2), (29734, 2), (29735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum316 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum317 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum318 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum316 (mem148 Elkies28.K28Q030.datum316 hm0) ⟨29733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum317 (mem148 Elkies28.K28Q030.datum317 hm1) ⟨29734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum318 (mem148 Elkies28.K28Q030.datum318 hm2) ⟨29735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138605

namespace Row138606
local instance : Fact (Nat.Prime 347317) := ⟨Elkies28.K28Q030.datum319.prime⟩
noncomputable def split : SplitData 347317 where
  t0 := Elkies28.K28Q030.datum319.translatedRoot
  t1 := Elkies28.K28Q030.datum320.translatedRoot
  t2 := Elkies28.K28Q030.datum321.translatedRoot
  exponent := Elkies28.K28Q030.datum319.exponent
  root0 := Elkies28.K28Q030.datum319.root
  root1 := Elkies28.K28Q030.datum320.root
  root2 := Elkies28.K28Q030.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29736, by decide⟩ ⟨29737, by decide⟩ ⟨29738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138606) = [(29736, 2), (29737, 2), (29738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum319 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum320 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum321 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum319 (mem148 Elkies28.K28Q030.datum319 hm0) ⟨29736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum320 (mem148 Elkies28.K28Q030.datum320 hm1) ⟨29737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum321 (mem148 Elkies28.K28Q030.datum321 hm2) ⟨29738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138606

namespace Row138607
local instance : Fact (Nat.Prime 347411) := ⟨Elkies28.K28Q030.datum326.prime⟩
noncomputable def split : SplitData 347411 where
  t0 := Elkies28.K28Q030.datum326.translatedRoot
  t1 := Elkies28.K28Q030.datum327.translatedRoot
  t2 := Elkies28.K28Q030.datum328.translatedRoot
  exponent := Elkies28.K28Q030.datum326.exponent
  root0 := Elkies28.K28Q030.datum326.root
  root1 := Elkies28.K28Q030.datum327.root
  root2 := Elkies28.K28Q030.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29743, by decide⟩ ⟨29744, by decide⟩ ⟨29745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138607) = [(29743, 2), (29744, 2), (29745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum326 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum327 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum328 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum326 (mem148 Elkies28.K28Q030.datum326 hm0) ⟨29743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum327 (mem148 Elkies28.K28Q030.datum327 hm1) ⟨29744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum328 (mem148 Elkies28.K28Q030.datum328 hm2) ⟨29745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138607

namespace Row138608
local instance : Fact (Nat.Prime 347489) := ⟨Elkies28.K28Q030.datum329.prime⟩
noncomputable def split : SplitData 347489 where
  t0 := Elkies28.K28Q030.datum329.translatedRoot
  t1 := Elkies28.K28Q030.datum330.translatedRoot
  t2 := Elkies28.K28Q030.datum331.translatedRoot
  exponent := Elkies28.K28Q030.datum329.exponent
  root0 := Elkies28.K28Q030.datum329.root
  root1 := Elkies28.K28Q030.datum330.root
  root2 := Elkies28.K28Q030.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29746, by decide⟩ ⟨29747, by decide⟩ ⟨29748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138608) = [(29746, 2), (29747, 2), (29748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum329 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum330 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum331 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum329 (mem148 Elkies28.K28Q030.datum329 hm0) ⟨29746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum330 (mem148 Elkies28.K28Q030.datum330 hm1) ⟨29747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum331 (mem148 Elkies28.K28Q030.datum331 hm2) ⟨29748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138608

namespace Row138609
local instance : Fact (Nat.Prime 347513) := ⟨Elkies28.K28Q030.datum333.prime⟩
noncomputable def split : SplitData 347513 where
  t0 := Elkies28.K28Q030.datum333.translatedRoot
  t1 := Elkies28.K28Q030.datum334.translatedRoot
  t2 := Elkies28.K28Q030.datum335.translatedRoot
  exponent := Elkies28.K28Q030.datum333.exponent
  root0 := Elkies28.K28Q030.datum333.root
  root1 := Elkies28.K28Q030.datum334.root
  root2 := Elkies28.K28Q030.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29750, by decide⟩ ⟨29751, by decide⟩ ⟨29752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138609) = [(29750, 2), (29751, 2), (29752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum333 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum334 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum335 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum333 (mem148 Elkies28.K28Q030.datum333 hm0) ⟨29750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum334 (mem148 Elkies28.K28Q030.datum334 hm1) ⟨29751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum335 (mem148 Elkies28.K28Q030.datum335 hm2) ⟨29752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138609

namespace Row138610
local instance : Fact (Nat.Prime 347519) := ⟨Elkies28.K28Q030.datum336.prime⟩
noncomputable def split : SplitData 347519 where
  t0 := Elkies28.K28Q030.datum336.translatedRoot
  t1 := Elkies28.K28Q030.datum337.translatedRoot
  t2 := Elkies28.K28Q030.datum338.translatedRoot
  exponent := Elkies28.K28Q030.datum336.exponent
  root0 := Elkies28.K28Q030.datum336.root
  root1 := Elkies28.K28Q030.datum337.root
  root2 := Elkies28.K28Q030.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29753, by decide⟩ ⟨29754, by decide⟩ ⟨29755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138610) = [(29753, 2), (29754, 2), (29755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum336 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum337 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum338 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum336 (mem148 Elkies28.K28Q030.datum336 hm0) ⟨29753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum337 (mem148 Elkies28.K28Q030.datum337 hm1) ⟨29754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum338 (mem148 Elkies28.K28Q030.datum338 hm2) ⟨29755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138610

namespace Row138611
local instance : Fact (Nat.Prime 347539) := ⟨Elkies28.K28Q030.datum340.prime⟩
noncomputable def split : SplitData 347539 where
  t0 := Elkies28.K28Q030.datum340.translatedRoot
  t1 := Elkies28.K28Q030.datum341.translatedRoot
  t2 := Elkies28.K28Q030.datum342.translatedRoot
  exponent := Elkies28.K28Q030.datum340.exponent
  root0 := Elkies28.K28Q030.datum340.root
  root1 := Elkies28.K28Q030.datum341.root
  root2 := Elkies28.K28Q030.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29757, by decide⟩ ⟨29758, by decide⟩ ⟨29759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138611) = [(29757, 2), (29758, 2), (29759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum340 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum341 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum342 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum340 (mem148 Elkies28.K28Q030.datum340 hm0) ⟨29757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum341 (mem148 Elkies28.K28Q030.datum341 hm1) ⟨29758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum342 (mem148 Elkies28.K28Q030.datum342 hm2) ⟨29759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138611

namespace Row138612
local instance : Fact (Nat.Prime 347591) := ⟨Elkies28.K28Q030.datum343.prime⟩
noncomputable def split : SplitData 347591 where
  t0 := Elkies28.K28Q030.datum343.translatedRoot
  t1 := Elkies28.K28Q030.datum344.translatedRoot
  t2 := Elkies28.K28Q030.datum345.translatedRoot
  exponent := Elkies28.K28Q030.datum343.exponent
  root0 := Elkies28.K28Q030.datum343.root
  root1 := Elkies28.K28Q030.datum344.root
  root2 := Elkies28.K28Q030.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29760, by decide⟩ ⟨29761, by decide⟩ ⟨29762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138612) = [(29760, 2), (29761, 2), (29762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum343 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum344 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum345 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum343 (mem148 Elkies28.K28Q030.datum343 hm0) ⟨29760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum344 (mem148 Elkies28.K28Q030.datum344 hm1) ⟨29761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum345 (mem148 Elkies28.K28Q030.datum345 hm2) ⟨29762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138612

namespace Row138613
local instance : Fact (Nat.Prime 347729) := ⟨Elkies28.K28Q030.datum350.prime⟩
noncomputable def split : SplitData 347729 where
  t0 := Elkies28.K28Q030.datum350.translatedRoot
  t1 := Elkies28.K28Q030.datum351.translatedRoot
  t2 := Elkies28.K28Q030.datum352.translatedRoot
  exponent := Elkies28.K28Q030.datum350.exponent
  root0 := Elkies28.K28Q030.datum350.root
  root1 := Elkies28.K28Q030.datum351.root
  root2 := Elkies28.K28Q030.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29767, by decide⟩ ⟨29768, by decide⟩ ⟨29769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138613) = [(29767, 2), (29768, 2), (29769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum350 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum351 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum352 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum350 (mem148 Elkies28.K28Q030.datum350 hm0) ⟨29767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum351 (mem148 Elkies28.K28Q030.datum351 hm1) ⟨29768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum352 (mem148 Elkies28.K28Q030.datum352 hm2) ⟨29769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138613

namespace Row138614
local instance : Fact (Nat.Prime 347747) := ⟨Elkies28.K28Q030.datum353.prime⟩
noncomputable def split : SplitData 347747 where
  t0 := Elkies28.K28Q030.datum353.translatedRoot
  t1 := Elkies28.K28Q030.datum354.translatedRoot
  t2 := Elkies28.K28Q030.datum355.translatedRoot
  exponent := Elkies28.K28Q030.datum353.exponent
  root0 := Elkies28.K28Q030.datum353.root
  root1 := Elkies28.K28Q030.datum354.root
  root2 := Elkies28.K28Q030.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29770, by decide⟩ ⟨29771, by decide⟩ ⟨29772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138614) = [(29770, 2), (29771, 2), (29772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum353 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum354 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum355 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum353 (mem148 Elkies28.K28Q030.datum353 hm0) ⟨29770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum354 (mem148 Elkies28.K28Q030.datum354 hm1) ⟨29771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum355 (mem148 Elkies28.K28Q030.datum355 hm2) ⟨29772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138614

namespace Row138615
local instance : Fact (Nat.Prime 347773) := ⟨Elkies28.K28Q030.datum357.prime⟩
noncomputable def split : SplitData 347773 where
  t0 := Elkies28.K28Q030.datum357.translatedRoot
  t1 := Elkies28.K28Q030.datum358.translatedRoot
  t2 := Elkies28.K28Q030.datum359.translatedRoot
  exponent := Elkies28.K28Q030.datum357.exponent
  root0 := Elkies28.K28Q030.datum357.root
  root1 := Elkies28.K28Q030.datum358.root
  root2 := Elkies28.K28Q030.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29774, by decide⟩ ⟨29775, by decide⟩ ⟨29776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138615) = [(29774, 2), (29775, 2), (29776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum357 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum358 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum359 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum357 (mem148 Elkies28.K28Q030.datum357 hm0) ⟨29774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum358 (mem148 Elkies28.K28Q030.datum358 hm1) ⟨29775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum359 (mem148 Elkies28.K28Q030.datum359 hm2) ⟨29776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138615

namespace Row138616
local instance : Fact (Nat.Prime 347821) := ⟨Elkies28.K28Q030.datum362.prime⟩
noncomputable def split : SplitData 347821 where
  t0 := Elkies28.K28Q030.datum362.translatedRoot
  t1 := Elkies28.K28Q030.datum363.translatedRoot
  t2 := Elkies28.K28Q030.datum364.translatedRoot
  exponent := Elkies28.K28Q030.datum362.exponent
  root0 := Elkies28.K28Q030.datum362.root
  root1 := Elkies28.K28Q030.datum363.root
  root2 := Elkies28.K28Q030.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29779, by decide⟩ ⟨29780, by decide⟩ ⟨29781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138616) = [(29779, 2), (29780, 2), (29781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum362 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum363 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum364 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum362 (mem148 Elkies28.K28Q030.datum362 hm0) ⟨29779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum363 (mem148 Elkies28.K28Q030.datum363 hm1) ⟨29780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum364 (mem148 Elkies28.K28Q030.datum364 hm2) ⟨29781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138616

namespace Row138617
local instance : Fact (Nat.Prime 347929) := ⟨Elkies28.K28Q030.datum369.prime⟩
noncomputable def split : SplitData 347929 where
  t0 := Elkies28.K28Q030.datum369.translatedRoot
  t1 := Elkies28.K28Q030.datum370.translatedRoot
  t2 := Elkies28.K28Q030.datum371.translatedRoot
  exponent := Elkies28.K28Q030.datum369.exponent
  root0 := Elkies28.K28Q030.datum369.root
  root1 := Elkies28.K28Q030.datum370.root
  root2 := Elkies28.K28Q030.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29786, by decide⟩ ⟨29787, by decide⟩ ⟨29788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138617) = [(29786, 2), (29787, 2), (29788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum369 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum370 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum371 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum369 (mem148 Elkies28.K28Q030.datum369 hm0) ⟨29786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum370 (mem148 Elkies28.K28Q030.datum370 hm1) ⟨29787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum371 (mem148 Elkies28.K28Q030.datum371 hm2) ⟨29788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138617

namespace Row138618
local instance : Fact (Nat.Prime 347933) := ⟨Elkies28.K28Q030.datum372.prime⟩
noncomputable def split : SplitData 347933 where
  t0 := Elkies28.K28Q030.datum372.translatedRoot
  t1 := Elkies28.K28Q030.datum373.translatedRoot
  t2 := Elkies28.K28Q030.datum374.translatedRoot
  exponent := Elkies28.K28Q030.datum372.exponent
  root0 := Elkies28.K28Q030.datum372.root
  root1 := Elkies28.K28Q030.datum373.root
  root2 := Elkies28.K28Q030.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29789, by decide⟩ ⟨29790, by decide⟩ ⟨29791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138618) = [(29789, 2), (29790, 2), (29791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum372 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum373 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum374 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum372 (mem148 Elkies28.K28Q030.datum372 hm0) ⟨29789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum373 (mem148 Elkies28.K28Q030.datum373 hm1) ⟨29790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum374 (mem148 Elkies28.K28Q030.datum374 hm2) ⟨29791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138618

namespace Row138619
local instance : Fact (Nat.Prime 347989) := ⟨Elkies28.K28Q030.datum379.prime⟩
noncomputable def split : SplitData 347989 where
  t0 := Elkies28.K28Q030.datum379.translatedRoot
  t1 := Elkies28.K28Q030.datum380.translatedRoot
  t2 := Elkies28.K28Q030.datum381.translatedRoot
  exponent := Elkies28.K28Q030.datum379.exponent
  root0 := Elkies28.K28Q030.datum379.root
  root1 := Elkies28.K28Q030.datum380.root
  root2 := Elkies28.K28Q030.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29796, by decide⟩ ⟨29797, by decide⟩ ⟨29798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138619) = [(29796, 2), (29797, 2), (29798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum379 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum380 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum381 ∈ Elkies28.K28C148.rawData := by simp [Elkies28.K28C148.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum379 (mem148 Elkies28.K28Q030.datum379 hm0) ⟨29796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum380 (mem148 Elkies28.K28Q030.datum380 hm1) ⟨29797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum381 (mem148 Elkies28.K28Q030.datum381 hm2) ⟨29798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138619

namespace Row138620
local instance : Fact (Nat.Prime 348077) := ⟨Elkies28.K28Q030.datum387.prime⟩
noncomputable def split : SplitData 348077 where
  t0 := Elkies28.K28Q030.datum387.translatedRoot
  t1 := Elkies28.K28Q030.datum388.translatedRoot
  t2 := Elkies28.K28Q030.datum389.translatedRoot
  exponent := Elkies28.K28Q030.datum387.exponent
  root0 := Elkies28.K28Q030.datum387.root
  root1 := Elkies28.K28Q030.datum388.root
  root2 := Elkies28.K28Q030.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29804, by decide⟩ ⟨29805, by decide⟩ ⟨29806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138620) = [(29804, 2), (29805, 2), (29806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum387 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum388 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum389 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum387 (mem149 Elkies28.K28Q030.datum387 hm0) ⟨29804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum388 (mem149 Elkies28.K28Q030.datum388 hm1) ⟨29805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q030.datum389 (mem149 Elkies28.K28Q030.datum389 hm2) ⟨29806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138620

namespace Row138621
local instance : Fact (Nat.Prime 348259) := ⟨Elkies28.K28Q030.datum399.prime⟩
noncomputable def split : SplitData 348259 where
  t0 := Elkies28.K28Q030.datum399.translatedRoot
  t1 := Elkies28.K28Q031.datum000.translatedRoot
  t2 := Elkies28.K28Q031.datum001.translatedRoot
  exponent := Elkies28.K28Q030.datum399.exponent
  root0 := Elkies28.K28Q030.datum399.root
  root1 := Elkies28.K28Q031.datum000.root
  root2 := Elkies28.K28Q031.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29816, by decide⟩ ⟨29817, by decide⟩ ⟨29818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138621) = [(29816, 2), (29817, 2), (29818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum399 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum000 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum001 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q030.datum399 (mem149 Elkies28.K28Q030.datum399 hm0) ⟨29816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum000 (mem149 Elkies28.K28Q031.datum000 hm1) ⟨29817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum001 (mem149 Elkies28.K28Q031.datum001 hm2) ⟨29818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138621

namespace Row138622
local instance : Fact (Nat.Prime 348431) := ⟨Elkies28.K28Q031.datum010.prime⟩
noncomputable def split : SplitData 348431 where
  t0 := Elkies28.K28Q031.datum010.translatedRoot
  t1 := Elkies28.K28Q031.datum011.translatedRoot
  t2 := Elkies28.K28Q031.datum012.translatedRoot
  exponent := Elkies28.K28Q031.datum010.exponent
  root0 := Elkies28.K28Q031.datum010.root
  root1 := Elkies28.K28Q031.datum011.root
  root2 := Elkies28.K28Q031.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29827, by decide⟩ ⟨29828, by decide⟩ ⟨29829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138622) = [(29827, 2), (29828, 2), (29829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum010 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum011 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum012 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum010 (mem149 Elkies28.K28Q031.datum010 hm0) ⟨29827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum011 (mem149 Elkies28.K28Q031.datum011 hm1) ⟨29828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum012 (mem149 Elkies28.K28Q031.datum012 hm2) ⟨29829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138622

namespace Row138623
local instance : Fact (Nat.Prime 348433) := ⟨Elkies28.K28Q031.datum013.prime⟩
noncomputable def split : SplitData 348433 where
  t0 := Elkies28.K28Q031.datum013.translatedRoot
  t1 := Elkies28.K28Q031.datum014.translatedRoot
  t2 := Elkies28.K28Q031.datum015.translatedRoot
  exponent := Elkies28.K28Q031.datum013.exponent
  root0 := Elkies28.K28Q031.datum013.root
  root1 := Elkies28.K28Q031.datum014.root
  root2 := Elkies28.K28Q031.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29830, by decide⟩ ⟨29831, by decide⟩ ⟨29832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138623) = [(29830, 2), (29831, 2), (29832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum013 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum014 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum015 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum013 (mem149 Elkies28.K28Q031.datum013 hm0) ⟨29830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum014 (mem149 Elkies28.K28Q031.datum014 hm1) ⟨29831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum015 (mem149 Elkies28.K28Q031.datum015 hm2) ⟨29832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138623

namespace Row138624
local instance : Fact (Nat.Prime 348463) := ⟨Elkies28.K28Q031.datum018.prime⟩
noncomputable def split : SplitData 348463 where
  t0 := Elkies28.K28Q031.datum018.translatedRoot
  t1 := Elkies28.K28Q031.datum019.translatedRoot
  t2 := Elkies28.K28Q031.datum020.translatedRoot
  exponent := Elkies28.K28Q031.datum018.exponent
  root0 := Elkies28.K28Q031.datum018.root
  root1 := Elkies28.K28Q031.datum019.root
  root2 := Elkies28.K28Q031.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29835, by decide⟩ ⟨29836, by decide⟩ ⟨29837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138624) = [(29835, 2), (29836, 2), (29837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum018 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum019 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum020 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum018 (mem149 Elkies28.K28Q031.datum018 hm0) ⟨29835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum019 (mem149 Elkies28.K28Q031.datum019 hm1) ⟨29836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum020 (mem149 Elkies28.K28Q031.datum020 hm2) ⟨29837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138624

namespace Row138625
local instance : Fact (Nat.Prime 348883) := ⟨Elkies28.K28Q031.datum042.prime⟩
noncomputable def split : SplitData 348883 where
  t0 := Elkies28.K28Q031.datum042.translatedRoot
  t1 := Elkies28.K28Q031.datum043.translatedRoot
  t2 := Elkies28.K28Q031.datum044.translatedRoot
  exponent := Elkies28.K28Q031.datum042.exponent
  root0 := Elkies28.K28Q031.datum042.root
  root1 := Elkies28.K28Q031.datum043.root
  root2 := Elkies28.K28Q031.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29859, by decide⟩ ⟨29860, by decide⟩ ⟨29861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138625) = [(29859, 2), (29860, 2), (29861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum042 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum043 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum044 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum042 (mem149 Elkies28.K28Q031.datum042 hm0) ⟨29859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum043 (mem149 Elkies28.K28Q031.datum043 hm1) ⟨29860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum044 (mem149 Elkies28.K28Q031.datum044 hm2) ⟨29861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138625

namespace Row138626
local instance : Fact (Nat.Prime 349007) := ⟨Elkies28.K28Q031.datum048.prime⟩
noncomputable def split : SplitData 349007 where
  t0 := Elkies28.K28Q031.datum048.translatedRoot
  t1 := Elkies28.K28Q031.datum049.translatedRoot
  t2 := Elkies28.K28Q031.datum050.translatedRoot
  exponent := Elkies28.K28Q031.datum048.exponent
  root0 := Elkies28.K28Q031.datum048.root
  root1 := Elkies28.K28Q031.datum049.root
  root2 := Elkies28.K28Q031.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29865, by decide⟩ ⟨29866, by decide⟩ ⟨29867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138626) = [(29865, 2), (29866, 2), (29867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum048 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum049 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum050 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum048 (mem149 Elkies28.K28Q031.datum048 hm0) ⟨29865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum049 (mem149 Elkies28.K28Q031.datum049 hm1) ⟨29866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum050 (mem149 Elkies28.K28Q031.datum050 hm2) ⟨29867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138626

namespace Row138627
local instance : Fact (Nat.Prime 349081) := ⟨Elkies28.K28Q031.datum054.prime⟩
noncomputable def split : SplitData 349081 where
  t0 := Elkies28.K28Q031.datum054.translatedRoot
  t1 := Elkies28.K28Q031.datum055.translatedRoot
  t2 := Elkies28.K28Q031.datum056.translatedRoot
  exponent := Elkies28.K28Q031.datum054.exponent
  root0 := Elkies28.K28Q031.datum054.root
  root1 := Elkies28.K28Q031.datum055.root
  root2 := Elkies28.K28Q031.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29871, by decide⟩ ⟨29872, by decide⟩ ⟨29873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138627) = [(29871, 2), (29872, 2), (29873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum054 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum055 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum056 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum054 (mem149 Elkies28.K28Q031.datum054 hm0) ⟨29871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum055 (mem149 Elkies28.K28Q031.datum055 hm1) ⟨29872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum056 (mem149 Elkies28.K28Q031.datum056 hm2) ⟨29873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138627

namespace Row138628
local instance : Fact (Nat.Prime 349187) := ⟨Elkies28.K28Q031.datum063.prime⟩
noncomputable def split : SplitData 349187 where
  t0 := Elkies28.K28Q031.datum063.translatedRoot
  t1 := Elkies28.K28Q031.datum064.translatedRoot
  t2 := Elkies28.K28Q031.datum065.translatedRoot
  exponent := Elkies28.K28Q031.datum063.exponent
  root0 := Elkies28.K28Q031.datum063.root
  root1 := Elkies28.K28Q031.datum064.root
  root2 := Elkies28.K28Q031.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29880, by decide⟩ ⟨29881, by decide⟩ ⟨29882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138628) = [(29880, 2), (29881, 2), (29882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum063 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum064 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum065 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum063 (mem149 Elkies28.K28Q031.datum063 hm0) ⟨29880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum064 (mem149 Elkies28.K28Q031.datum064 hm1) ⟨29881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum065 (mem149 Elkies28.K28Q031.datum065 hm2) ⟨29882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138628

namespace Row138629
local instance : Fact (Nat.Prime 349207) := ⟨Elkies28.K28Q031.datum067.prime⟩
noncomputable def split : SplitData 349207 where
  t0 := Elkies28.K28Q031.datum067.translatedRoot
  t1 := Elkies28.K28Q031.datum068.translatedRoot
  t2 := Elkies28.K28Q031.datum069.translatedRoot
  exponent := Elkies28.K28Q031.datum067.exponent
  root0 := Elkies28.K28Q031.datum067.root
  root1 := Elkies28.K28Q031.datum068.root
  root2 := Elkies28.K28Q031.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29884, by decide⟩ ⟨29885, by decide⟩ ⟨29886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138629) = [(29884, 2), (29885, 2), (29886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum067 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum068 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum069 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum067 (mem149 Elkies28.K28Q031.datum067 hm0) ⟨29884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum068 (mem149 Elkies28.K28Q031.datum068 hm1) ⟨29885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum069 (mem149 Elkies28.K28Q031.datum069 hm2) ⟨29886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138629

namespace Row138630
local instance : Fact (Nat.Prime 349291) := ⟨Elkies28.K28Q031.datum072.prime⟩
noncomputable def split : SplitData 349291 where
  t0 := Elkies28.K28Q031.datum072.translatedRoot
  t1 := Elkies28.K28Q031.datum073.translatedRoot
  t2 := Elkies28.K28Q031.datum074.translatedRoot
  exponent := Elkies28.K28Q031.datum072.exponent
  root0 := Elkies28.K28Q031.datum072.root
  root1 := Elkies28.K28Q031.datum073.root
  root2 := Elkies28.K28Q031.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29889, by decide⟩ ⟨29890, by decide⟩ ⟨29891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138630) = [(29889, 2), (29890, 2), (29891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum072 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum073 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum074 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum072 (mem149 Elkies28.K28Q031.datum072 hm0) ⟨29889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum073 (mem149 Elkies28.K28Q031.datum073 hm1) ⟨29890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum074 (mem149 Elkies28.K28Q031.datum074 hm2) ⟨29891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138630

namespace Row138631
local instance : Fact (Nat.Prime 349343) := ⟨Elkies28.K28Q031.datum079.prime⟩
noncomputable def split : SplitData 349343 where
  t0 := Elkies28.K28Q031.datum079.translatedRoot
  t1 := Elkies28.K28Q031.datum080.translatedRoot
  t2 := Elkies28.K28Q031.datum081.translatedRoot
  exponent := Elkies28.K28Q031.datum079.exponent
  root0 := Elkies28.K28Q031.datum079.root
  root1 := Elkies28.K28Q031.datum080.root
  root2 := Elkies28.K28Q031.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29896, by decide⟩ ⟨29897, by decide⟩ ⟨29898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138631) = [(29896, 2), (29897, 2), (29898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum079 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum080 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum081 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum079 (mem149 Elkies28.K28Q031.datum079 hm0) ⟨29896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum080 (mem149 Elkies28.K28Q031.datum080 hm1) ⟨29897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum081 (mem149 Elkies28.K28Q031.datum081 hm2) ⟨29898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138631

namespace Row138632
local instance : Fact (Nat.Prime 349409) := ⟨Elkies28.K28Q031.datum088.prime⟩
noncomputable def split : SplitData 349409 where
  t0 := Elkies28.K28Q031.datum088.translatedRoot
  t1 := Elkies28.K28Q031.datum089.translatedRoot
  t2 := Elkies28.K28Q031.datum090.translatedRoot
  exponent := Elkies28.K28Q031.datum088.exponent
  root0 := Elkies28.K28Q031.datum088.root
  root1 := Elkies28.K28Q031.datum089.root
  root2 := Elkies28.K28Q031.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29905, by decide⟩ ⟨29906, by decide⟩ ⟨29907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138632) = [(29905, 2), (29906, 2), (29907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum088 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum089 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum090 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum088 (mem149 Elkies28.K28Q031.datum088 hm0) ⟨29905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum089 (mem149 Elkies28.K28Q031.datum089 hm1) ⟨29906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum090 (mem149 Elkies28.K28Q031.datum090 hm2) ⟨29907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138632

namespace Row138633
local instance : Fact (Nat.Prime 349471) := ⟨Elkies28.K28Q031.datum092.prime⟩
noncomputable def split : SplitData 349471 where
  t0 := Elkies28.K28Q031.datum092.translatedRoot
  t1 := Elkies28.K28Q031.datum093.translatedRoot
  t2 := Elkies28.K28Q031.datum094.translatedRoot
  exponent := Elkies28.K28Q031.datum092.exponent
  root0 := Elkies28.K28Q031.datum092.root
  root1 := Elkies28.K28Q031.datum093.root
  root2 := Elkies28.K28Q031.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29909, by decide⟩ ⟨29910, by decide⟩ ⟨29911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138633) = [(29909, 2), (29910, 2), (29911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum092 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum093 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum094 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum092 (mem149 Elkies28.K28Q031.datum092 hm0) ⟨29909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum093 (mem149 Elkies28.K28Q031.datum093 hm1) ⟨29910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum094 (mem149 Elkies28.K28Q031.datum094 hm2) ⟨29911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138633

namespace Row138634
local instance : Fact (Nat.Prime 349477) := ⟨Elkies28.K28Q031.datum095.prime⟩
noncomputable def split : SplitData 349477 where
  t0 := Elkies28.K28Q031.datum095.translatedRoot
  t1 := Elkies28.K28Q031.datum096.translatedRoot
  t2 := Elkies28.K28Q031.datum097.translatedRoot
  exponent := Elkies28.K28Q031.datum095.exponent
  root0 := Elkies28.K28Q031.datum095.root
  root1 := Elkies28.K28Q031.datum096.root
  root2 := Elkies28.K28Q031.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29912, by decide⟩ ⟨29913, by decide⟩ ⟨29914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138634) = [(29912, 2), (29913, 2), (29914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum095 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum096 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum097 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum095 (mem149 Elkies28.K28Q031.datum095 hm0) ⟨29912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum096 (mem149 Elkies28.K28Q031.datum096 hm1) ⟨29913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum097 (mem149 Elkies28.K28Q031.datum097 hm2) ⟨29914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138634

namespace Row138635
local instance : Fact (Nat.Prime 349801) := ⟨Elkies28.K28Q031.datum114.prime⟩
noncomputable def split : SplitData 349801 where
  t0 := Elkies28.K28Q031.datum114.translatedRoot
  t1 := Elkies28.K28Q031.datum115.translatedRoot
  t2 := Elkies28.K28Q031.datum116.translatedRoot
  exponent := Elkies28.K28Q031.datum114.exponent
  root0 := Elkies28.K28Q031.datum114.root
  root1 := Elkies28.K28Q031.datum115.root
  root2 := Elkies28.K28Q031.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29931, by decide⟩ ⟨29932, by decide⟩ ⟨29933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138635) = [(29931, 2), (29932, 2), (29933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum114 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum115 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum116 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum114 (mem149 Elkies28.K28Q031.datum114 hm0) ⟨29931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum115 (mem149 Elkies28.K28Q031.datum115 hm1) ⟨29932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum116 (mem149 Elkies28.K28Q031.datum116 hm2) ⟨29933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138635

namespace Row138636
local instance : Fact (Nat.Prime 349841) := ⟨Elkies28.K28Q031.datum120.prime⟩
noncomputable def split : SplitData 349841 where
  t0 := Elkies28.K28Q031.datum120.translatedRoot
  t1 := Elkies28.K28Q031.datum121.translatedRoot
  t2 := Elkies28.K28Q031.datum122.translatedRoot
  exponent := Elkies28.K28Q031.datum120.exponent
  root0 := Elkies28.K28Q031.datum120.root
  root1 := Elkies28.K28Q031.datum121.root
  root2 := Elkies28.K28Q031.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29937, by decide⟩ ⟨29938, by decide⟩ ⟨29939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138636) = [(29937, 2), (29938, 2), (29939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum120 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum121 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum122 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum120 (mem149 Elkies28.K28Q031.datum120 hm0) ⟨29937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum121 (mem149 Elkies28.K28Q031.datum121 hm1) ⟨29938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum122 (mem149 Elkies28.K28Q031.datum122 hm2) ⟨29939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138636

namespace Row138637
local instance : Fact (Nat.Prime 349903) := ⟨Elkies28.K28Q031.datum123.prime⟩
noncomputable def split : SplitData 349903 where
  t0 := Elkies28.K28Q031.datum123.translatedRoot
  t1 := Elkies28.K28Q031.datum124.translatedRoot
  t2 := Elkies28.K28Q031.datum125.translatedRoot
  exponent := Elkies28.K28Q031.datum123.exponent
  root0 := Elkies28.K28Q031.datum123.root
  root1 := Elkies28.K28Q031.datum124.root
  root2 := Elkies28.K28Q031.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29940, by decide⟩ ⟨29941, by decide⟩ ⟨29942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138637) = [(29940, 2), (29941, 2), (29942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum123 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum124 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum125 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum123 (mem149 Elkies28.K28Q031.datum123 hm0) ⟨29940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum124 (mem149 Elkies28.K28Q031.datum124 hm1) ⟨29941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum125 (mem149 Elkies28.K28Q031.datum125 hm2) ⟨29942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138637

namespace Row138638
local instance : Fact (Nat.Prime 349981) := ⟨Elkies28.K28Q031.datum132.prime⟩
noncomputable def split : SplitData 349981 where
  t0 := Elkies28.K28Q031.datum132.translatedRoot
  t1 := Elkies28.K28Q031.datum133.translatedRoot
  t2 := Elkies28.K28Q031.datum134.translatedRoot
  exponent := Elkies28.K28Q031.datum132.exponent
  root0 := Elkies28.K28Q031.datum132.root
  root1 := Elkies28.K28Q031.datum133.root
  root2 := Elkies28.K28Q031.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29949, by decide⟩ ⟨29950, by decide⟩ ⟨29951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138638) = [(29949, 2), (29950, 2), (29951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum132 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum133 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum134 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum132 (mem149 Elkies28.K28Q031.datum132 hm0) ⟨29949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum133 (mem149 Elkies28.K28Q031.datum133 hm1) ⟨29950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum134 (mem149 Elkies28.K28Q031.datum134 hm2) ⟨29951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138638

namespace Row138639
local instance : Fact (Nat.Prime 350137) := ⟨Elkies28.K28Q031.datum140.prime⟩
noncomputable def split : SplitData 350137 where
  t0 := Elkies28.K28Q031.datum140.translatedRoot
  t1 := Elkies28.K28Q031.datum141.translatedRoot
  t2 := Elkies28.K28Q031.datum142.translatedRoot
  exponent := Elkies28.K28Q031.datum140.exponent
  root0 := Elkies28.K28Q031.datum140.root
  root1 := Elkies28.K28Q031.datum141.root
  root2 := Elkies28.K28Q031.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29957, by decide⟩ ⟨29958, by decide⟩ ⟨29959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138639) = [(29957, 2), (29958, 2), (29959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum140 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum141 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum142 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum140 (mem149 Elkies28.K28Q031.datum140 hm0) ⟨29957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum141 (mem149 Elkies28.K28Q031.datum141 hm1) ⟨29958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum142 (mem149 Elkies28.K28Q031.datum142 hm2) ⟨29959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138639

namespace Row138640
local instance : Fact (Nat.Prime 350249) := ⟨Elkies28.K28Q031.datum146.prime⟩
noncomputable def split : SplitData 350249 where
  t0 := Elkies28.K28Q031.datum146.translatedRoot
  t1 := Elkies28.K28Q031.datum147.translatedRoot
  t2 := Elkies28.K28Q031.datum148.translatedRoot
  exponent := Elkies28.K28Q031.datum146.exponent
  root0 := Elkies28.K28Q031.datum146.root
  root1 := Elkies28.K28Q031.datum147.root
  root2 := Elkies28.K28Q031.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29963, by decide⟩ ⟨29964, by decide⟩ ⟨29965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138640) = [(29963, 2), (29964, 2), (29965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum146 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum147 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum148 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum146 (mem149 Elkies28.K28Q031.datum146 hm0) ⟨29963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum147 (mem149 Elkies28.K28Q031.datum147 hm1) ⟨29964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum148 (mem149 Elkies28.K28Q031.datum148 hm2) ⟨29965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138640

namespace Row138641
local instance : Fact (Nat.Prime 350447) := ⟨Elkies28.K28Q031.datum155.prime⟩
noncomputable def split : SplitData 350447 where
  t0 := Elkies28.K28Q031.datum155.translatedRoot
  t1 := Elkies28.K28Q031.datum156.translatedRoot
  t2 := Elkies28.K28Q031.datum157.translatedRoot
  exponent := Elkies28.K28Q031.datum155.exponent
  root0 := Elkies28.K28Q031.datum155.root
  root1 := Elkies28.K28Q031.datum156.root
  root2 := Elkies28.K28Q031.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29972, by decide⟩ ⟨29973, by decide⟩ ⟨29974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138641) = [(29972, 2), (29973, 2), (29974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum155 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum156 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum157 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum155 (mem149 Elkies28.K28Q031.datum155 hm0) ⟨29972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum156 (mem149 Elkies28.K28Q031.datum156 hm1) ⟨29973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum157 (mem149 Elkies28.K28Q031.datum157 hm2) ⟨29974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138641

namespace Row138642
local instance : Fact (Nat.Prime 350453) := ⟨Elkies28.K28Q031.datum158.prime⟩
noncomputable def split : SplitData 350453 where
  t0 := Elkies28.K28Q031.datum158.translatedRoot
  t1 := Elkies28.K28Q031.datum159.translatedRoot
  t2 := Elkies28.K28Q031.datum160.translatedRoot
  exponent := Elkies28.K28Q031.datum158.exponent
  root0 := Elkies28.K28Q031.datum158.root
  root1 := Elkies28.K28Q031.datum159.root
  root2 := Elkies28.K28Q031.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29975, by decide⟩ ⟨29976, by decide⟩ ⟨29977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138642) = [(29975, 2), (29976, 2), (29977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum158 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum159 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum160 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum158 (mem149 Elkies28.K28Q031.datum158 hm0) ⟨29975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum159 (mem149 Elkies28.K28Q031.datum159 hm1) ⟨29976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum160 (mem149 Elkies28.K28Q031.datum160 hm2) ⟨29977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138642

namespace Row138643
local instance : Fact (Nat.Prime 350549) := ⟨Elkies28.K28Q031.datum163.prime⟩
noncomputable def split : SplitData 350549 where
  t0 := Elkies28.K28Q031.datum163.translatedRoot
  t1 := Elkies28.K28Q031.datum164.translatedRoot
  t2 := Elkies28.K28Q031.datum165.translatedRoot
  exponent := Elkies28.K28Q031.datum163.exponent
  root0 := Elkies28.K28Q031.datum163.root
  root1 := Elkies28.K28Q031.datum164.root
  root2 := Elkies28.K28Q031.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29980, by decide⟩ ⟨29981, by decide⟩ ⟨29982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138643) = [(29980, 2), (29981, 2), (29982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum163 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum164 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum165 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum163 (mem149 Elkies28.K28Q031.datum163 hm0) ⟨29980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum164 (mem149 Elkies28.K28Q031.datum164 hm1) ⟨29981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum165 (mem149 Elkies28.K28Q031.datum165 hm2) ⟨29982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138643

namespace Row138644
local instance : Fact (Nat.Prime 350629) := ⟨Elkies28.K28Q031.datum169.prime⟩
noncomputable def split : SplitData 350629 where
  t0 := Elkies28.K28Q031.datum169.translatedRoot
  t1 := Elkies28.K28Q031.datum170.translatedRoot
  t2 := Elkies28.K28Q031.datum171.translatedRoot
  exponent := Elkies28.K28Q031.datum169.exponent
  root0 := Elkies28.K28Q031.datum169.root
  root1 := Elkies28.K28Q031.datum170.root
  root2 := Elkies28.K28Q031.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29986, by decide⟩ ⟨29987, by decide⟩ ⟨29988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138644) = [(29986, 2), (29987, 2), (29988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum169 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum170 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum171 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum169 (mem149 Elkies28.K28Q031.datum169 hm0) ⟨29986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum170 (mem149 Elkies28.K28Q031.datum170 hm1) ⟨29987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum171 (mem149 Elkies28.K28Q031.datum171 hm2) ⟨29988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138644

namespace Row138645
local instance : Fact (Nat.Prime 350663) := ⟨Elkies28.K28Q031.datum173.prime⟩
noncomputable def split : SplitData 350663 where
  t0 := Elkies28.K28Q031.datum173.translatedRoot
  t1 := Elkies28.K28Q031.datum174.translatedRoot
  t2 := Elkies28.K28Q031.datum175.translatedRoot
  exponent := Elkies28.K28Q031.datum173.exponent
  root0 := Elkies28.K28Q031.datum173.root
  root1 := Elkies28.K28Q031.datum174.root
  root2 := Elkies28.K28Q031.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29990, by decide⟩ ⟨29991, by decide⟩ ⟨29992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138645) = [(29990, 2), (29991, 2), (29992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum173 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum174 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum175 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum173 (mem149 Elkies28.K28Q031.datum173 hm0) ⟨29990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum174 (mem149 Elkies28.K28Q031.datum174 hm1) ⟨29991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum175 (mem149 Elkies28.K28Q031.datum175 hm2) ⟨29992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138645

namespace Row138646
local instance : Fact (Nat.Prime 350729) := ⟨Elkies28.K28Q031.datum179.prime⟩
noncomputable def split : SplitData 350729 where
  t0 := Elkies28.K28Q031.datum179.translatedRoot
  t1 := Elkies28.K28Q031.datum180.translatedRoot
  t2 := Elkies28.K28Q031.datum181.translatedRoot
  exponent := Elkies28.K28Q031.datum179.exponent
  root0 := Elkies28.K28Q031.datum179.root
  root1 := Elkies28.K28Q031.datum180.root
  root2 := Elkies28.K28Q031.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29996, by decide⟩ ⟨29997, by decide⟩ ⟨29998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138646) = [(29996, 2), (29997, 2), (29998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum179 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum180 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum181 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum179 (mem149 Elkies28.K28Q031.datum179 hm0) ⟨29996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum180 (mem149 Elkies28.K28Q031.datum180 hm1) ⟨29997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum181 (mem149 Elkies28.K28Q031.datum181 hm2) ⟨29998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138646

namespace Row138647
local instance : Fact (Nat.Prime 350731) := ⟨Elkies28.K28Q031.datum182.prime⟩
noncomputable def split : SplitData 350731 where
  t0 := Elkies28.K28Q031.datum182.translatedRoot
  t1 := Elkies28.K28Q031.datum183.translatedRoot
  t2 := Elkies28.K28Q031.datum184.translatedRoot
  exponent := Elkies28.K28Q031.datum182.exponent
  root0 := Elkies28.K28Q031.datum182.root
  root1 := Elkies28.K28Q031.datum183.root
  root2 := Elkies28.K28Q031.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29999, by decide⟩ ⟨30000, by decide⟩ ⟨30001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138647) = [(29999, 2), (30000, 2), (30001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum182 ∈ Elkies28.K28C149.rawData := by simp [Elkies28.K28C149.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum183 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum184 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum182 (mem149 Elkies28.K28Q031.datum182 hm0) ⟨29999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum183 (mem150 Elkies28.K28Q031.datum183 hm1) ⟨30000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum184 (mem150 Elkies28.K28Q031.datum184 hm2) ⟨30001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138647

def part000 : List (Fin 149155) := [rowFin 138548, rowFin 138549, rowFin 138550, rowFin 138551, rowFin 138552, rowFin 138553, rowFin 138554, rowFin 138555, rowFin 138556, rowFin 138557]

def part001 : List (Fin 149155) := [rowFin 138558, rowFin 138559, rowFin 138560, rowFin 138561, rowFin 138562, rowFin 138563, rowFin 138564, rowFin 138565, rowFin 138566, rowFin 138567]

def part002 : List (Fin 149155) := [rowFin 138568, rowFin 138569, rowFin 138570, rowFin 138571, rowFin 138572, rowFin 138573, rowFin 138574, rowFin 138575, rowFin 138576, rowFin 138577]

def part003 : List (Fin 149155) := [rowFin 138578, rowFin 138579, rowFin 138580, rowFin 138581, rowFin 138582, rowFin 138583, rowFin 138584, rowFin 138585, rowFin 138586, rowFin 138587]

def part004 : List (Fin 149155) := [rowFin 138588, rowFin 138589, rowFin 138590, rowFin 138591, rowFin 138592, rowFin 138593, rowFin 138594, rowFin 138595, rowFin 138596, rowFin 138597]

def part005 : List (Fin 149155) := [rowFin 138598, rowFin 138599, rowFin 138600, rowFin 138601, rowFin 138602, rowFin 138603, rowFin 138604, rowFin 138605, rowFin 138606, rowFin 138607]

def part006 : List (Fin 149155) := [rowFin 138608, rowFin 138609, rowFin 138610, rowFin 138611, rowFin 138612, rowFin 138613, rowFin 138614, rowFin 138615, rowFin 138616, rowFin 138617]

def part007 : List (Fin 149155) := [rowFin 138618, rowFin 138619, rowFin 138620, rowFin 138621, rowFin 138622, rowFin 138623, rowFin 138624, rowFin 138625, rowFin 138626, rowFin 138627]

def part008 : List (Fin 149155) := [rowFin 138628, rowFin 138629, rowFin 138630, rowFin 138631, rowFin 138632, rowFin 138633, rowFin 138634, rowFin 138635, rowFin 138636, rowFin 138637]

def part009 : List (Fin 149155) := [rowFin 138638, rowFin 138639, rowFin 138640, rowFin 138641, rowFin 138642, rowFin 138643, rowFin 138644, rowFin 138645, rowFin 138646, rowFin 138647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138548.done (And.intro Row138549.done (And.intro Row138550.done (And.intro Row138551.done (And.intro Row138552.done (And.intro Row138553.done (And.intro Row138554.done (And.intro Row138555.done (And.intro Row138556.done (Row138557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138558.done (And.intro Row138559.done (And.intro Row138560.done (And.intro Row138561.done (And.intro Row138562.done (And.intro Row138563.done (And.intro Row138564.done (And.intro Row138565.done (And.intro Row138566.done (Row138567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138568.done (And.intro Row138569.done (And.intro Row138570.done (And.intro Row138571.done (And.intro Row138572.done (And.intro Row138573.done (And.intro Row138574.done (And.intro Row138575.done (And.intro Row138576.done (Row138577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138578.done (And.intro Row138579.done (And.intro Row138580.done (And.intro Row138581.done (And.intro Row138582.done (And.intro Row138583.done (And.intro Row138584.done (And.intro Row138585.done (And.intro Row138586.done (Row138587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138588.done (And.intro Row138589.done (And.intro Row138590.done (And.intro Row138591.done (And.intro Row138592.done (And.intro Row138593.done (And.intro Row138594.done (And.intro Row138595.done (And.intro Row138596.done (Row138597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138598.done (And.intro Row138599.done (And.intro Row138600.done (And.intro Row138601.done (And.intro Row138602.done (And.intro Row138603.done (And.intro Row138604.done (And.intro Row138605.done (And.intro Row138606.done (Row138607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138608.done (And.intro Row138609.done (And.intro Row138610.done (And.intro Row138611.done (And.intro Row138612.done (And.intro Row138613.done (And.intro Row138614.done (And.intro Row138615.done (And.intro Row138616.done (Row138617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138618.done (And.intro Row138619.done (And.intro Row138620.done (And.intro Row138621.done (And.intro Row138622.done (And.intro Row138623.done (And.intro Row138624.done (And.intro Row138625.done (And.intro Row138626.done (Row138627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138628.done (And.intro Row138629.done (And.intro Row138630.done (And.intro Row138631.done (And.intro Row138632.done (And.intro Row138633.done (And.intro Row138634.done (And.intro Row138635.done (And.intro Row138636.done (Row138637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138638.done (And.intro Row138639.done (And.intro Row138640.done (And.intro Row138641.done (And.intro Row138642.done (And.intro Row138643.done (And.intro Row138644.done (And.intro Row138645.done (And.intro Row138646.done (Row138647.done)))))))))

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
end Elkies28.ScalarShards.G050
