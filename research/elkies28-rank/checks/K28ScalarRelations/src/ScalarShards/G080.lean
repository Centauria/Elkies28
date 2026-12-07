import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q074
import roots.K28Z000

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G080
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem236 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C236.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem237 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C237.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem238 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C238.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem239 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C239.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N029.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

namespace Row141548
local instance : Fact (Nat.Prime 576391) := ⟨Elkies28.K28Q074.datum254.prime⟩
noncomputable def split : SplitData 576391 where
  t0 := Elkies28.K28Q074.datum254.translatedRoot
  t1 := Elkies28.K28Q074.datum255.translatedRoot
  t2 := Elkies28.K28Q074.datum256.translatedRoot
  exponent := Elkies28.K28Q074.datum254.exponent
  root0 := Elkies28.K28Q074.datum254.root
  root1 := Elkies28.K28Q074.datum255.root
  root2 := Elkies28.K28Q074.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47271, by decide⟩ ⟨47272, by decide⟩ ⟨47273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141548) = [(47271, 2), (47272, 2), (47273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum254 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum255 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum256 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum254 (mem236 Elkies28.K28Q074.datum254 hm0) ⟨47271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum255 (mem236 Elkies28.K28Q074.datum255 hm1) ⟨47272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum256 (mem236 Elkies28.K28Q074.datum256 hm2) ⟨47273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141548

namespace Row141549
local instance : Fact (Nat.Prime 576469) := ⟨Elkies28.K28Q074.datum260.prime⟩
noncomputable def split : SplitData 576469 where
  t0 := Elkies28.K28Q074.datum260.translatedRoot
  t1 := Elkies28.K28Q074.datum261.translatedRoot
  t2 := Elkies28.K28Q074.datum262.translatedRoot
  exponent := Elkies28.K28Q074.datum260.exponent
  root0 := Elkies28.K28Q074.datum260.root
  root1 := Elkies28.K28Q074.datum261.root
  root2 := Elkies28.K28Q074.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47277, by decide⟩ ⟨47278, by decide⟩ ⟨47279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141549) = [(47277, 2), (47278, 2), (47279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum260 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum261 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum262 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum260 (mem236 Elkies28.K28Q074.datum260 hm0) ⟨47277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum261 (mem236 Elkies28.K28Q074.datum261 hm1) ⟨47278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum262 (mem236 Elkies28.K28Q074.datum262 hm2) ⟨47279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141549

namespace Row141550
local instance : Fact (Nat.Prime 576509) := ⟨Elkies28.K28Q074.datum264.prime⟩
noncomputable def split : SplitData 576509 where
  t0 := Elkies28.K28Q074.datum264.translatedRoot
  t1 := Elkies28.K28Q074.datum265.translatedRoot
  t2 := Elkies28.K28Q074.datum266.translatedRoot
  exponent := Elkies28.K28Q074.datum264.exponent
  root0 := Elkies28.K28Q074.datum264.root
  root1 := Elkies28.K28Q074.datum265.root
  root2 := Elkies28.K28Q074.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47281, by decide⟩ ⟨47282, by decide⟩ ⟨47283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141550) = [(47281, 2), (47282, 2), (47283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum264 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum265 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum266 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum264 (mem236 Elkies28.K28Q074.datum264 hm0) ⟨47281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum265 (mem236 Elkies28.K28Q074.datum265 hm1) ⟨47282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum266 (mem236 Elkies28.K28Q074.datum266 hm2) ⟨47283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141550

namespace Row141551
local instance : Fact (Nat.Prime 576637) := ⟨Elkies28.K28Q074.datum271.prime⟩
noncomputable def split : SplitData 576637 where
  t0 := Elkies28.K28Q074.datum271.translatedRoot
  t1 := Elkies28.K28Q074.datum272.translatedRoot
  t2 := Elkies28.K28Q074.datum273.translatedRoot
  exponent := Elkies28.K28Q074.datum271.exponent
  root0 := Elkies28.K28Q074.datum271.root
  root1 := Elkies28.K28Q074.datum272.root
  root2 := Elkies28.K28Q074.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47288, by decide⟩ ⟨47289, by decide⟩ ⟨47290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141551) = [(47288, 2), (47289, 2), (47290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum271 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum272 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum273 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum271 (mem236 Elkies28.K28Q074.datum271 hm0) ⟨47288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum272 (mem236 Elkies28.K28Q074.datum272 hm1) ⟨47289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum273 (mem236 Elkies28.K28Q074.datum273 hm2) ⟨47290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141551

namespace Row141552
local instance : Fact (Nat.Prime 576659) := ⟨Elkies28.K28Q074.datum274.prime⟩
noncomputable def split : SplitData 576659 where
  t0 := Elkies28.K28Q074.datum274.translatedRoot
  t1 := Elkies28.K28Q074.datum275.translatedRoot
  t2 := Elkies28.K28Q074.datum276.translatedRoot
  exponent := Elkies28.K28Q074.datum274.exponent
  root0 := Elkies28.K28Q074.datum274.root
  root1 := Elkies28.K28Q074.datum275.root
  root2 := Elkies28.K28Q074.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47291, by decide⟩ ⟨47292, by decide⟩ ⟨47293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141552) = [(47291, 2), (47292, 2), (47293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum274 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum275 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum276 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum274 (mem236 Elkies28.K28Q074.datum274 hm0) ⟨47291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum275 (mem236 Elkies28.K28Q074.datum275 hm1) ⟨47292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum276 (mem236 Elkies28.K28Q074.datum276 hm2) ⟨47293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141552

namespace Row141553
local instance : Fact (Nat.Prime 576739) := ⟨Elkies28.K28Q074.datum283.prime⟩
noncomputable def split : SplitData 576739 where
  t0 := Elkies28.K28Q074.datum283.translatedRoot
  t1 := Elkies28.K28Q074.datum284.translatedRoot
  t2 := Elkies28.K28Q074.datum285.translatedRoot
  exponent := Elkies28.K28Q074.datum283.exponent
  root0 := Elkies28.K28Q074.datum283.root
  root1 := Elkies28.K28Q074.datum284.root
  root2 := Elkies28.K28Q074.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47300, by decide⟩ ⟨47301, by decide⟩ ⟨47302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141553) = [(47300, 2), (47301, 2), (47302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum283 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum284 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum285 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum283 (mem236 Elkies28.K28Q074.datum283 hm0) ⟨47300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum284 (mem236 Elkies28.K28Q074.datum284 hm1) ⟨47301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum285 (mem236 Elkies28.K28Q074.datum285 hm2) ⟨47302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141553

namespace Row141554
local instance : Fact (Nat.Prime 576757) := ⟨Elkies28.K28Q074.datum286.prime⟩
noncomputable def split : SplitData 576757 where
  t0 := Elkies28.K28Q074.datum286.translatedRoot
  t1 := Elkies28.K28Q074.datum287.translatedRoot
  t2 := Elkies28.K28Q074.datum288.translatedRoot
  exponent := Elkies28.K28Q074.datum286.exponent
  root0 := Elkies28.K28Q074.datum286.root
  root1 := Elkies28.K28Q074.datum287.root
  root2 := Elkies28.K28Q074.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47303, by decide⟩ ⟨47304, by decide⟩ ⟨47305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141554) = [(47303, 2), (47304, 2), (47305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum286 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum287 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum288 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum286 (mem236 Elkies28.K28Q074.datum286 hm0) ⟨47303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum287 (mem236 Elkies28.K28Q074.datum287 hm1) ⟨47304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum288 (mem236 Elkies28.K28Q074.datum288 hm2) ⟨47305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141554

namespace Row141555
local instance : Fact (Nat.Prime 576787) := ⟨Elkies28.K28Q074.datum290.prime⟩
noncomputable def split : SplitData 576787 where
  t0 := Elkies28.K28Q074.datum290.translatedRoot
  t1 := Elkies28.K28Q074.datum291.translatedRoot
  t2 := Elkies28.K28Q074.datum292.translatedRoot
  exponent := Elkies28.K28Q074.datum290.exponent
  root0 := Elkies28.K28Q074.datum290.root
  root1 := Elkies28.K28Q074.datum291.root
  root2 := Elkies28.K28Q074.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47307, by decide⟩ ⟨47308, by decide⟩ ⟨47309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141555) = [(47307, 2), (47308, 2), (47309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum290 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum291 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum292 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum290 (mem236 Elkies28.K28Q074.datum290 hm0) ⟨47307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum291 (mem236 Elkies28.K28Q074.datum291 hm1) ⟨47308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum292 (mem236 Elkies28.K28Q074.datum292 hm2) ⟨47309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141555

namespace Row141556
local instance : Fact (Nat.Prime 576949) := ⟨Elkies28.K28Q074.datum298.prime⟩
noncomputable def split : SplitData 576949 where
  t0 := Elkies28.K28Q074.datum298.translatedRoot
  t1 := Elkies28.K28Q074.datum299.translatedRoot
  t2 := Elkies28.K28Q074.datum300.translatedRoot
  exponent := Elkies28.K28Q074.datum298.exponent
  root0 := Elkies28.K28Q074.datum298.root
  root1 := Elkies28.K28Q074.datum299.root
  root2 := Elkies28.K28Q074.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47315, by decide⟩ ⟨47316, by decide⟩ ⟨47317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141556) = [(47315, 2), (47316, 2), (47317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum298 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum299 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum300 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum298 (mem236 Elkies28.K28Q074.datum298 hm0) ⟨47315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum299 (mem236 Elkies28.K28Q074.datum299 hm1) ⟨47316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum300 (mem236 Elkies28.K28Q074.datum300 hm2) ⟨47317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141556

namespace Row141557
local instance : Fact (Nat.Prime 577043) := ⟨Elkies28.K28Q074.datum303.prime⟩
noncomputable def split : SplitData 577043 where
  t0 := Elkies28.K28Q074.datum303.translatedRoot
  t1 := Elkies28.K28Q074.datum304.translatedRoot
  t2 := Elkies28.K28Q074.datum305.translatedRoot
  exponent := Elkies28.K28Q074.datum303.exponent
  root0 := Elkies28.K28Q074.datum303.root
  root1 := Elkies28.K28Q074.datum304.root
  root2 := Elkies28.K28Q074.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47320, by decide⟩ ⟨47321, by decide⟩ ⟨47322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141557) = [(47320, 2), (47321, 2), (47322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum303 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum304 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum305 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum303 (mem236 Elkies28.K28Q074.datum303 hm0) ⟨47320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum304 (mem236 Elkies28.K28Q074.datum304 hm1) ⟨47321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum305 (mem236 Elkies28.K28Q074.datum305 hm2) ⟨47322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141557

namespace Row141558
local instance : Fact (Nat.Prime 577067) := ⟨Elkies28.K28Q074.datum307.prime⟩
noncomputable def split : SplitData 577067 where
  t0 := Elkies28.K28Q074.datum307.translatedRoot
  t1 := Elkies28.K28Q074.datum308.translatedRoot
  t2 := Elkies28.K28Q074.datum309.translatedRoot
  exponent := Elkies28.K28Q074.datum307.exponent
  root0 := Elkies28.K28Q074.datum307.root
  root1 := Elkies28.K28Q074.datum308.root
  root2 := Elkies28.K28Q074.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47324, by decide⟩ ⟨47325, by decide⟩ ⟨47326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141558) = [(47324, 2), (47325, 2), (47326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum307 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum308 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum309 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum307 (mem236 Elkies28.K28Q074.datum307 hm0) ⟨47324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum308 (mem236 Elkies28.K28Q074.datum308 hm1) ⟨47325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum309 (mem236 Elkies28.K28Q074.datum309 hm2) ⟨47326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141558

namespace Row141559
local instance : Fact (Nat.Prime 577081) := ⟨Elkies28.K28Q074.datum311.prime⟩
noncomputable def split : SplitData 577081 where
  t0 := Elkies28.K28Q074.datum311.translatedRoot
  t1 := Elkies28.K28Q074.datum312.translatedRoot
  t2 := Elkies28.K28Q074.datum313.translatedRoot
  exponent := Elkies28.K28Q074.datum311.exponent
  root0 := Elkies28.K28Q074.datum311.root
  root1 := Elkies28.K28Q074.datum312.root
  root2 := Elkies28.K28Q074.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47328, by decide⟩ ⟨47329, by decide⟩ ⟨47330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141559) = [(47328, 2), (47329, 2), (47330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum311 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum312 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum313 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum311 (mem236 Elkies28.K28Q074.datum311 hm0) ⟨47328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum312 (mem236 Elkies28.K28Q074.datum312 hm1) ⟨47329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum313 (mem236 Elkies28.K28Q074.datum313 hm2) ⟨47330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141559

namespace Row141560
local instance : Fact (Nat.Prime 577427) := ⟨Elkies28.K28Q074.datum330.prime⟩
noncomputable def split : SplitData 577427 where
  t0 := Elkies28.K28Q074.datum330.translatedRoot
  t1 := Elkies28.K28Q074.datum331.translatedRoot
  t2 := Elkies28.K28Q074.datum332.translatedRoot
  exponent := Elkies28.K28Q074.datum330.exponent
  root0 := Elkies28.K28Q074.datum330.root
  root1 := Elkies28.K28Q074.datum331.root
  root2 := Elkies28.K28Q074.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47347, by decide⟩ ⟨47348, by decide⟩ ⟨47349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141560) = [(47347, 2), (47348, 2), (47349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum330 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum331 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum332 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum330 (mem236 Elkies28.K28Q074.datum330 hm0) ⟨47347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum331 (mem236 Elkies28.K28Q074.datum331 hm1) ⟨47348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum332 (mem236 Elkies28.K28Q074.datum332 hm2) ⟨47349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141560

namespace Row141561
local instance : Fact (Nat.Prime 577457) := ⟨Elkies28.K28Q074.datum333.prime⟩
noncomputable def split : SplitData 577457 where
  t0 := Elkies28.K28Q074.datum333.translatedRoot
  t1 := Elkies28.K28Q074.datum334.translatedRoot
  t2 := Elkies28.K28Q074.datum335.translatedRoot
  exponent := Elkies28.K28Q074.datum333.exponent
  root0 := Elkies28.K28Q074.datum333.root
  root1 := Elkies28.K28Q074.datum334.root
  root2 := Elkies28.K28Q074.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47350, by decide⟩ ⟨47351, by decide⟩ ⟨47352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141561) = [(47350, 2), (47351, 2), (47352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum333 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum334 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum335 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum333 (mem236 Elkies28.K28Q074.datum333 hm0) ⟨47350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum334 (mem236 Elkies28.K28Q074.datum334 hm1) ⟨47351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum335 (mem236 Elkies28.K28Q074.datum335 hm2) ⟨47352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141561

namespace Row141562
local instance : Fact (Nat.Prime 577523) := ⟨Elkies28.K28Q074.datum340.prime⟩
noncomputable def split : SplitData 577523 where
  t0 := Elkies28.K28Q074.datum340.translatedRoot
  t1 := Elkies28.K28Q074.datum341.translatedRoot
  t2 := Elkies28.K28Q074.datum342.translatedRoot
  exponent := Elkies28.K28Q074.datum340.exponent
  root0 := Elkies28.K28Q074.datum340.root
  root1 := Elkies28.K28Q074.datum341.root
  root2 := Elkies28.K28Q074.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47357, by decide⟩ ⟨47358, by decide⟩ ⟨47359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141562) = [(47357, 2), (47358, 2), (47359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum340 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum341 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum342 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum340 (mem236 Elkies28.K28Q074.datum340 hm0) ⟨47357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum341 (mem236 Elkies28.K28Q074.datum341 hm1) ⟨47358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum342 (mem236 Elkies28.K28Q074.datum342 hm2) ⟨47359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141562

namespace Row141563
local instance : Fact (Nat.Prime 577537) := ⟨Elkies28.K28Q074.datum344.prime⟩
noncomputable def split : SplitData 577537 where
  t0 := Elkies28.K28Q074.datum344.translatedRoot
  t1 := Elkies28.K28Q074.datum345.translatedRoot
  t2 := Elkies28.K28Q074.datum346.translatedRoot
  exponent := Elkies28.K28Q074.datum344.exponent
  root0 := Elkies28.K28Q074.datum344.root
  root1 := Elkies28.K28Q074.datum345.root
  root2 := Elkies28.K28Q074.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47361, by decide⟩ ⟨47362, by decide⟩ ⟨47363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141563) = [(47361, 2), (47362, 2), (47363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum344 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum345 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum346 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum344 (mem236 Elkies28.K28Q074.datum344 hm0) ⟨47361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum345 (mem236 Elkies28.K28Q074.datum345 hm1) ⟨47362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum346 (mem236 Elkies28.K28Q074.datum346 hm2) ⟨47363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141563

namespace Row141564
local instance : Fact (Nat.Prime 577879) := ⟨Elkies28.K28Q074.datum359.prime⟩
noncomputable def split : SplitData 577879 where
  t0 := Elkies28.K28Q074.datum359.translatedRoot
  t1 := Elkies28.K28Q074.datum360.translatedRoot
  t2 := Elkies28.K28Q074.datum361.translatedRoot
  exponent := Elkies28.K28Q074.datum359.exponent
  root0 := Elkies28.K28Q074.datum359.root
  root1 := Elkies28.K28Q074.datum360.root
  root2 := Elkies28.K28Q074.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47376, by decide⟩ ⟨47377, by decide⟩ ⟨47378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141564) = [(47376, 2), (47377, 2), (47378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum359 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum360 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum361 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum359 (mem236 Elkies28.K28Q074.datum359 hm0) ⟨47376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum360 (mem236 Elkies28.K28Q074.datum360 hm1) ⟨47377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum361 (mem236 Elkies28.K28Q074.datum361 hm2) ⟨47378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141564

namespace Row141565
local instance : Fact (Nat.Prime 577939) := ⟨Elkies28.K28Q074.datum367.prime⟩
noncomputable def split : SplitData 577939 where
  t0 := Elkies28.K28Q074.datum367.translatedRoot
  t1 := Elkies28.K28Q074.datum368.translatedRoot
  t2 := Elkies28.K28Q074.datum369.translatedRoot
  exponent := Elkies28.K28Q074.datum367.exponent
  root0 := Elkies28.K28Q074.datum367.root
  root1 := Elkies28.K28Q074.datum368.root
  root2 := Elkies28.K28Q074.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47384, by decide⟩ ⟨47385, by decide⟩ ⟨47386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141565) = [(47384, 2), (47385, 2), (47386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum367 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum368 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum369 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum367 (mem236 Elkies28.K28Q074.datum367 hm0) ⟨47384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum368 (mem236 Elkies28.K28Q074.datum368 hm1) ⟨47385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum369 (mem236 Elkies28.K28Q074.datum369 hm2) ⟨47386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141565

namespace Row141566
local instance : Fact (Nat.Prime 578063) := ⟨Elkies28.K28Q074.datum373.prime⟩
noncomputable def split : SplitData 578063 where
  t0 := Elkies28.K28Q074.datum373.translatedRoot
  t1 := Elkies28.K28Q074.datum374.translatedRoot
  t2 := Elkies28.K28Q074.datum375.translatedRoot
  exponent := Elkies28.K28Q074.datum373.exponent
  root0 := Elkies28.K28Q074.datum373.root
  root1 := Elkies28.K28Q074.datum374.root
  root2 := Elkies28.K28Q074.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47390, by decide⟩ ⟨47391, by decide⟩ ⟨47392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141566) = [(47390, 2), (47391, 2), (47392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum373 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum374 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum375 ∈ Elkies28.K28C236.rawData := by simp [Elkies28.K28C236.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum373 (mem236 Elkies28.K28Q074.datum373 hm0) ⟨47390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum374 (mem236 Elkies28.K28Q074.datum374 hm1) ⟨47391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum375 (mem236 Elkies28.K28Q074.datum375 hm2) ⟨47392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141566

namespace Row141567
local instance : Fact (Nat.Prime 578299) := ⟨Elkies28.K28Q074.datum385.prime⟩
noncomputable def split : SplitData 578299 where
  t0 := Elkies28.K28Q074.datum385.translatedRoot
  t1 := Elkies28.K28Q074.datum386.translatedRoot
  t2 := Elkies28.K28Q074.datum387.translatedRoot
  exponent := Elkies28.K28Q074.datum385.exponent
  root0 := Elkies28.K28Q074.datum385.root
  root1 := Elkies28.K28Q074.datum386.root
  root2 := Elkies28.K28Q074.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47402, by decide⟩ ⟨47403, by decide⟩ ⟨47404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141567) = [(47402, 2), (47403, 2), (47404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum385 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum386 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum387 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum385 (mem237 Elkies28.K28Q074.datum385 hm0) ⟨47402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum386 (mem237 Elkies28.K28Q074.datum386 hm1) ⟨47403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum387 (mem237 Elkies28.K28Q074.datum387 hm2) ⟨47404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141567

namespace Row141568
local instance : Fact (Nat.Prime 578407) := ⟨Elkies28.K28Q074.datum395.prime⟩
noncomputable def split : SplitData 578407 where
  t0 := Elkies28.K28Q074.datum395.translatedRoot
  t1 := Elkies28.K28Q074.datum396.translatedRoot
  t2 := Elkies28.K28Q074.datum397.translatedRoot
  exponent := Elkies28.K28Q074.datum395.exponent
  root0 := Elkies28.K28Q074.datum395.root
  root1 := Elkies28.K28Q074.datum396.root
  root2 := Elkies28.K28Q074.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47412, by decide⟩ ⟨47413, by decide⟩ ⟨47414, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141568) = [(47412, 2), (47413, 2), (47414, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum395 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum396 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum397 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum395 (mem237 Elkies28.K28Q074.datum395 hm0) ⟨47412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum396 (mem237 Elkies28.K28Q074.datum396 hm1) ⟨47413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum397 (mem237 Elkies28.K28Q074.datum397 hm2) ⟨47414, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141568

namespace Row141569
local instance : Fact (Nat.Prime 578419) := ⟨Elkies28.K28Q074.datum398.prime⟩
noncomputable def split : SplitData 578419 where
  t0 := Elkies28.K28Q074.datum398.translatedRoot
  t1 := Elkies28.K28Q074.datum399.translatedRoot
  t2 := Elkies28.K28Z000.datum000.translatedRoot
  exponent := Elkies28.K28Q074.datum398.exponent
  root0 := Elkies28.K28Q074.datum398.root
  root1 := Elkies28.K28Q074.datum399.root
  root2 := Elkies28.K28Z000.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47415, by decide⟩ ⟨47416, by decide⟩ ⟨47417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141569) = [(47415, 2), (47416, 2), (47417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum398 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum399 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum000 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q074.datum398 (mem237 Elkies28.K28Q074.datum398 hm0) ⟨47415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q074.datum399 (mem237 Elkies28.K28Q074.datum399 hm1) ⟨47416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum000 (mem237 Elkies28.K28Z000.datum000 hm2) ⟨47417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141569

namespace Row141570
local instance : Fact (Nat.Prime 578453) := ⟨Elkies28.K28Z000.datum002.prime⟩
noncomputable def split : SplitData 578453 where
  t0 := Elkies28.K28Z000.datum002.translatedRoot
  t1 := Elkies28.K28Z000.datum003.translatedRoot
  t2 := Elkies28.K28Z000.datum004.translatedRoot
  exponent := Elkies28.K28Z000.datum002.exponent
  root0 := Elkies28.K28Z000.datum002.root
  root1 := Elkies28.K28Z000.datum003.root
  root2 := Elkies28.K28Z000.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47419, by decide⟩ ⟨47420, by decide⟩ ⟨47421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141570) = [(47419, 2), (47420, 2), (47421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum002 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum003 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum004 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum002 (mem237 Elkies28.K28Z000.datum002 hm0) ⟨47419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum003 (mem237 Elkies28.K28Z000.datum003 hm1) ⟨47420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum004 (mem237 Elkies28.K28Z000.datum004 hm2) ⟨47421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141570

namespace Row141571
local instance : Fact (Nat.Prime 578563) := ⟨Elkies28.K28Z000.datum010.prime⟩
noncomputable def split : SplitData 578563 where
  t0 := Elkies28.K28Z000.datum010.translatedRoot
  t1 := Elkies28.K28Z000.datum011.translatedRoot
  t2 := Elkies28.K28Z000.datum012.translatedRoot
  exponent := Elkies28.K28Z000.datum010.exponent
  root0 := Elkies28.K28Z000.datum010.root
  root1 := Elkies28.K28Z000.datum011.root
  root2 := Elkies28.K28Z000.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47427, by decide⟩ ⟨47428, by decide⟩ ⟨47429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141571) = [(47427, 2), (47428, 2), (47429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum010 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum011 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum012 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum010 (mem237 Elkies28.K28Z000.datum010 hm0) ⟨47427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum011 (mem237 Elkies28.K28Z000.datum011 hm1) ⟨47428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum012 (mem237 Elkies28.K28Z000.datum012 hm2) ⟨47429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141571

namespace Row141572
local instance : Fact (Nat.Prime 578621) := ⟨Elkies28.K28Z000.datum018.prime⟩
noncomputable def split : SplitData 578621 where
  t0 := Elkies28.K28Z000.datum018.translatedRoot
  t1 := Elkies28.K28Z000.datum019.translatedRoot
  t2 := Elkies28.K28Z000.datum020.translatedRoot
  exponent := Elkies28.K28Z000.datum018.exponent
  root0 := Elkies28.K28Z000.datum018.root
  root1 := Elkies28.K28Z000.datum019.root
  root2 := Elkies28.K28Z000.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47435, by decide⟩ ⟨47436, by decide⟩ ⟨47437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141572) = [(47435, 2), (47436, 2), (47437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum018 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum019 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum020 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum018 (mem237 Elkies28.K28Z000.datum018 hm0) ⟨47435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum019 (mem237 Elkies28.K28Z000.datum019 hm1) ⟨47436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum020 (mem237 Elkies28.K28Z000.datum020 hm2) ⟨47437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141572

namespace Row141573
local instance : Fact (Nat.Prime 578647) := ⟨Elkies28.K28Z000.datum021.prime⟩
noncomputable def split : SplitData 578647 where
  t0 := Elkies28.K28Z000.datum021.translatedRoot
  t1 := Elkies28.K28Z000.datum022.translatedRoot
  t2 := Elkies28.K28Z000.datum023.translatedRoot
  exponent := Elkies28.K28Z000.datum021.exponent
  root0 := Elkies28.K28Z000.datum021.root
  root1 := Elkies28.K28Z000.datum022.root
  root2 := Elkies28.K28Z000.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47438, by decide⟩ ⟨47439, by decide⟩ ⟨47440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141573) = [(47438, 2), (47439, 2), (47440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum021 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum022 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum023 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum021 (mem237 Elkies28.K28Z000.datum021 hm0) ⟨47438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum022 (mem237 Elkies28.K28Z000.datum022 hm1) ⟨47439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum023 (mem237 Elkies28.K28Z000.datum023 hm2) ⟨47440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141573

namespace Row141574
local instance : Fact (Nat.Prime 578659) := ⟨Elkies28.K28Z000.datum024.prime⟩
noncomputable def split : SplitData 578659 where
  t0 := Elkies28.K28Z000.datum024.translatedRoot
  t1 := Elkies28.K28Z000.datum025.translatedRoot
  t2 := Elkies28.K28Z000.datum026.translatedRoot
  exponent := Elkies28.K28Z000.datum024.exponent
  root0 := Elkies28.K28Z000.datum024.root
  root1 := Elkies28.K28Z000.datum025.root
  root2 := Elkies28.K28Z000.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47441, by decide⟩ ⟨47442, by decide⟩ ⟨47443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141574) = [(47441, 2), (47442, 2), (47443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum024 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum025 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum026 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum024 (mem237 Elkies28.K28Z000.datum024 hm0) ⟨47441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum025 (mem237 Elkies28.K28Z000.datum025 hm1) ⟨47442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum026 (mem237 Elkies28.K28Z000.datum026 hm2) ⟨47443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141574

namespace Row141575
local instance : Fact (Nat.Prime 578701) := ⟨Elkies28.K28Z000.datum029.prime⟩
noncomputable def split : SplitData 578701 where
  t0 := Elkies28.K28Z000.datum029.translatedRoot
  t1 := Elkies28.K28Z000.datum030.translatedRoot
  t2 := Elkies28.K28Z000.datum031.translatedRoot
  exponent := Elkies28.K28Z000.datum029.exponent
  root0 := Elkies28.K28Z000.datum029.root
  root1 := Elkies28.K28Z000.datum030.root
  root2 := Elkies28.K28Z000.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47446, by decide⟩ ⟨47447, by decide⟩ ⟨47448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141575) = [(47446, 2), (47447, 2), (47448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum029 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum030 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum031 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum029 (mem237 Elkies28.K28Z000.datum029 hm0) ⟨47446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum030 (mem237 Elkies28.K28Z000.datum030 hm1) ⟨47447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum031 (mem237 Elkies28.K28Z000.datum031 hm2) ⟨47448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141575

namespace Row141576
local instance : Fact (Nat.Prime 578729) := ⟨Elkies28.K28Z000.datum033.prime⟩
noncomputable def split : SplitData 578729 where
  t0 := Elkies28.K28Z000.datum033.translatedRoot
  t1 := Elkies28.K28Z000.datum034.translatedRoot
  t2 := Elkies28.K28Z000.datum035.translatedRoot
  exponent := Elkies28.K28Z000.datum033.exponent
  root0 := Elkies28.K28Z000.datum033.root
  root1 := Elkies28.K28Z000.datum034.root
  root2 := Elkies28.K28Z000.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47450, by decide⟩ ⟨47451, by decide⟩ ⟨47452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141576) = [(47450, 2), (47451, 2), (47452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum033 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum034 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum035 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum033 (mem237 Elkies28.K28Z000.datum033 hm0) ⟨47450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum034 (mem237 Elkies28.K28Z000.datum034 hm1) ⟨47451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum035 (mem237 Elkies28.K28Z000.datum035 hm2) ⟨47452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141576

namespace Row141577
local instance : Fact (Nat.Prime 578779) := ⟨Elkies28.K28Z000.datum038.prime⟩
noncomputable def split : SplitData 578779 where
  t0 := Elkies28.K28Z000.datum038.translatedRoot
  t1 := Elkies28.K28Z000.datum039.translatedRoot
  t2 := Elkies28.K28Z000.datum040.translatedRoot
  exponent := Elkies28.K28Z000.datum038.exponent
  root0 := Elkies28.K28Z000.datum038.root
  root1 := Elkies28.K28Z000.datum039.root
  root2 := Elkies28.K28Z000.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47455, by decide⟩ ⟨47456, by decide⟩ ⟨47457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141577) = [(47455, 2), (47456, 2), (47457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum038 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum039 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum040 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum038 (mem237 Elkies28.K28Z000.datum038 hm0) ⟨47455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum039 (mem237 Elkies28.K28Z000.datum039 hm1) ⟨47456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum040 (mem237 Elkies28.K28Z000.datum040 hm2) ⟨47457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141577

namespace Row141578
local instance : Fact (Nat.Prime 578819) := ⟨Elkies28.K28Z000.datum041.prime⟩
noncomputable def split : SplitData 578819 where
  t0 := Elkies28.K28Z000.datum041.translatedRoot
  t1 := Elkies28.K28Z000.datum042.translatedRoot
  t2 := Elkies28.K28Z000.datum043.translatedRoot
  exponent := Elkies28.K28Z000.datum041.exponent
  root0 := Elkies28.K28Z000.datum041.root
  root1 := Elkies28.K28Z000.datum042.root
  root2 := Elkies28.K28Z000.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47458, by decide⟩ ⟨47459, by decide⟩ ⟨47460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141578) = [(47458, 2), (47459, 2), (47460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum041 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum042 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum043 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum041 (mem237 Elkies28.K28Z000.datum041 hm0) ⟨47458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum042 (mem237 Elkies28.K28Z000.datum042 hm1) ⟨47459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum043 (mem237 Elkies28.K28Z000.datum043 hm2) ⟨47460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141578

namespace Row141579
local instance : Fact (Nat.Prime 578821) := ⟨Elkies28.K28Z000.datum044.prime⟩
noncomputable def split : SplitData 578821 where
  t0 := Elkies28.K28Z000.datum044.translatedRoot
  t1 := Elkies28.K28Z000.datum045.translatedRoot
  t2 := Elkies28.K28Z000.datum046.translatedRoot
  exponent := Elkies28.K28Z000.datum044.exponent
  root0 := Elkies28.K28Z000.datum044.root
  root1 := Elkies28.K28Z000.datum045.root
  root2 := Elkies28.K28Z000.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47461, by decide⟩ ⟨47462, by decide⟩ ⟨47463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141579) = [(47461, 2), (47462, 2), (47463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum044 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum045 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum046 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum044 (mem237 Elkies28.K28Z000.datum044 hm0) ⟨47461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum045 (mem237 Elkies28.K28Z000.datum045 hm1) ⟨47462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum046 (mem237 Elkies28.K28Z000.datum046 hm2) ⟨47463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141579

namespace Row141580
local instance : Fact (Nat.Prime 578827) := ⟨Elkies28.K28Z000.datum047.prime⟩
noncomputable def split : SplitData 578827 where
  t0 := Elkies28.K28Z000.datum047.translatedRoot
  t1 := Elkies28.K28Z000.datum048.translatedRoot
  t2 := Elkies28.K28Z000.datum049.translatedRoot
  exponent := Elkies28.K28Z000.datum047.exponent
  root0 := Elkies28.K28Z000.datum047.root
  root1 := Elkies28.K28Z000.datum048.root
  root2 := Elkies28.K28Z000.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47464, by decide⟩ ⟨47465, by decide⟩ ⟨47466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141580) = [(47464, 2), (47465, 2), (47466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum047 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum048 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum049 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum047 (mem237 Elkies28.K28Z000.datum047 hm0) ⟨47464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum048 (mem237 Elkies28.K28Z000.datum048 hm1) ⟨47465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum049 (mem237 Elkies28.K28Z000.datum049 hm2) ⟨47466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141580

namespace Row141581
local instance : Fact (Nat.Prime 578839) := ⟨Elkies28.K28Z000.datum050.prime⟩
noncomputable def split : SplitData 578839 where
  t0 := Elkies28.K28Z000.datum050.translatedRoot
  t1 := Elkies28.K28Z000.datum051.translatedRoot
  t2 := Elkies28.K28Z000.datum052.translatedRoot
  exponent := Elkies28.K28Z000.datum050.exponent
  root0 := Elkies28.K28Z000.datum050.root
  root1 := Elkies28.K28Z000.datum051.root
  root2 := Elkies28.K28Z000.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47467, by decide⟩ ⟨47468, by decide⟩ ⟨47469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141581) = [(47467, 2), (47468, 2), (47469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum050 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum051 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum052 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum050 (mem237 Elkies28.K28Z000.datum050 hm0) ⟨47467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum051 (mem237 Elkies28.K28Z000.datum051 hm1) ⟨47468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum052 (mem237 Elkies28.K28Z000.datum052 hm2) ⟨47469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141581

namespace Row141582
local instance : Fact (Nat.Prime 578957) := ⟨Elkies28.K28Z000.datum055.prime⟩
noncomputable def split : SplitData 578957 where
  t0 := Elkies28.K28Z000.datum055.translatedRoot
  t1 := Elkies28.K28Z000.datum056.translatedRoot
  t2 := Elkies28.K28Z000.datum057.translatedRoot
  exponent := Elkies28.K28Z000.datum055.exponent
  root0 := Elkies28.K28Z000.datum055.root
  root1 := Elkies28.K28Z000.datum056.root
  root2 := Elkies28.K28Z000.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47472, by decide⟩ ⟨47473, by decide⟩ ⟨47474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141582) = [(47472, 2), (47473, 2), (47474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum055 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum056 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum057 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum055 (mem237 Elkies28.K28Z000.datum055 hm0) ⟨47472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum056 (mem237 Elkies28.K28Z000.datum056 hm1) ⟨47473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum057 (mem237 Elkies28.K28Z000.datum057 hm2) ⟨47474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141582

namespace Row141583
local instance : Fact (Nat.Prime 578999) := ⟨Elkies28.K28Z000.datum058.prime⟩
noncomputable def split : SplitData 578999 where
  t0 := Elkies28.K28Z000.datum058.translatedRoot
  t1 := Elkies28.K28Z000.datum059.translatedRoot
  t2 := Elkies28.K28Z000.datum060.translatedRoot
  exponent := Elkies28.K28Z000.datum058.exponent
  root0 := Elkies28.K28Z000.datum058.root
  root1 := Elkies28.K28Z000.datum059.root
  root2 := Elkies28.K28Z000.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47475, by decide⟩ ⟨47476, by decide⟩ ⟨47477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141583) = [(47475, 2), (47476, 2), (47477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum058 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum059 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum060 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum058 (mem237 Elkies28.K28Z000.datum058 hm0) ⟨47475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum059 (mem237 Elkies28.K28Z000.datum059 hm1) ⟨47476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum060 (mem237 Elkies28.K28Z000.datum060 hm2) ⟨47477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141583

namespace Row141584
local instance : Fact (Nat.Prime 579263) := ⟨Elkies28.K28Z000.datum070.prime⟩
noncomputable def split : SplitData 579263 where
  t0 := Elkies28.K28Z000.datum070.translatedRoot
  t1 := Elkies28.K28Z000.datum071.translatedRoot
  t2 := Elkies28.K28Z000.datum072.translatedRoot
  exponent := Elkies28.K28Z000.datum070.exponent
  root0 := Elkies28.K28Z000.datum070.root
  root1 := Elkies28.K28Z000.datum071.root
  root2 := Elkies28.K28Z000.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47487, by decide⟩ ⟨47488, by decide⟩ ⟨47489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141584) = [(47487, 2), (47488, 2), (47489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum070 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum071 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum072 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum070 (mem237 Elkies28.K28Z000.datum070 hm0) ⟨47487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum071 (mem237 Elkies28.K28Z000.datum071 hm1) ⟨47488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum072 (mem237 Elkies28.K28Z000.datum072 hm2) ⟨47489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141584

namespace Row141585
local instance : Fact (Nat.Prime 579281) := ⟨Elkies28.K28Z000.datum073.prime⟩
noncomputable def split : SplitData 579281 where
  t0 := Elkies28.K28Z000.datum073.translatedRoot
  t1 := Elkies28.K28Z000.datum074.translatedRoot
  t2 := Elkies28.K28Z000.datum075.translatedRoot
  exponent := Elkies28.K28Z000.datum073.exponent
  root0 := Elkies28.K28Z000.datum073.root
  root1 := Elkies28.K28Z000.datum074.root
  root2 := Elkies28.K28Z000.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47490, by decide⟩ ⟨47491, by decide⟩ ⟨47492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141585) = [(47490, 2), (47491, 2), (47492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum073 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum074 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum075 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum073 (mem237 Elkies28.K28Z000.datum073 hm0) ⟨47490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum074 (mem237 Elkies28.K28Z000.datum074 hm1) ⟨47491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum075 (mem237 Elkies28.K28Z000.datum075 hm2) ⟨47492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141585

namespace Row141586
local instance : Fact (Nat.Prime 579379) := ⟨Elkies28.K28Z000.datum080.prime⟩
noncomputable def split : SplitData 579379 where
  t0 := Elkies28.K28Z000.datum080.translatedRoot
  t1 := Elkies28.K28Z000.datum081.translatedRoot
  t2 := Elkies28.K28Z000.datum082.translatedRoot
  exponent := Elkies28.K28Z000.datum080.exponent
  root0 := Elkies28.K28Z000.datum080.root
  root1 := Elkies28.K28Z000.datum081.root
  root2 := Elkies28.K28Z000.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47497, by decide⟩ ⟨47498, by decide⟩ ⟨47499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141586) = [(47497, 2), (47498, 2), (47499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum080 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum081 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum082 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum080 (mem237 Elkies28.K28Z000.datum080 hm0) ⟨47497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum081 (mem237 Elkies28.K28Z000.datum081 hm1) ⟨47498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum082 (mem237 Elkies28.K28Z000.datum082 hm2) ⟨47499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141586

namespace Row141587
local instance : Fact (Nat.Prime 579407) := ⟨Elkies28.K28Z000.datum083.prime⟩
noncomputable def split : SplitData 579407 where
  t0 := Elkies28.K28Z000.datum083.translatedRoot
  t1 := Elkies28.K28Z000.datum084.translatedRoot
  t2 := Elkies28.K28Z000.datum085.translatedRoot
  exponent := Elkies28.K28Z000.datum083.exponent
  root0 := Elkies28.K28Z000.datum083.root
  root1 := Elkies28.K28Z000.datum084.root
  root2 := Elkies28.K28Z000.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47500, by decide⟩ ⟨47501, by decide⟩ ⟨47502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141587) = [(47500, 2), (47501, 2), (47502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum083 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum084 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum085 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum083 (mem237 Elkies28.K28Z000.datum083 hm0) ⟨47500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum084 (mem237 Elkies28.K28Z000.datum084 hm1) ⟨47501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum085 (mem237 Elkies28.K28Z000.datum085 hm2) ⟨47502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141587

namespace Row141588
local instance : Fact (Nat.Prime 579427) := ⟨Elkies28.K28Z000.datum087.prime⟩
noncomputable def split : SplitData 579427 where
  t0 := Elkies28.K28Z000.datum087.translatedRoot
  t1 := Elkies28.K28Z000.datum088.translatedRoot
  t2 := Elkies28.K28Z000.datum089.translatedRoot
  exponent := Elkies28.K28Z000.datum087.exponent
  root0 := Elkies28.K28Z000.datum087.root
  root1 := Elkies28.K28Z000.datum088.root
  root2 := Elkies28.K28Z000.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47504, by decide⟩ ⟨47505, by decide⟩ ⟨47506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141588) = [(47504, 2), (47505, 2), (47506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum087 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum088 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum089 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum087 (mem237 Elkies28.K28Z000.datum087 hm0) ⟨47504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum088 (mem237 Elkies28.K28Z000.datum088 hm1) ⟨47505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum089 (mem237 Elkies28.K28Z000.datum089 hm2) ⟨47506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141588

namespace Row141589
local instance : Fact (Nat.Prime 579473) := ⟨Elkies28.K28Z000.datum092.prime⟩
noncomputable def split : SplitData 579473 where
  t0 := Elkies28.K28Z000.datum092.translatedRoot
  t1 := Elkies28.K28Z000.datum093.translatedRoot
  t2 := Elkies28.K28Z000.datum094.translatedRoot
  exponent := Elkies28.K28Z000.datum092.exponent
  root0 := Elkies28.K28Z000.datum092.root
  root1 := Elkies28.K28Z000.datum093.root
  root2 := Elkies28.K28Z000.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47509, by decide⟩ ⟨47510, by decide⟩ ⟨47511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141589) = [(47509, 2), (47510, 2), (47511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum092 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum093 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum094 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum092 (mem237 Elkies28.K28Z000.datum092 hm0) ⟨47509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum093 (mem237 Elkies28.K28Z000.datum093 hm1) ⟨47510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum094 (mem237 Elkies28.K28Z000.datum094 hm2) ⟨47511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141589

namespace Row141590
local instance : Fact (Nat.Prime 579497) := ⟨Elkies28.K28Z000.datum095.prime⟩
noncomputable def split : SplitData 579497 where
  t0 := Elkies28.K28Z000.datum095.translatedRoot
  t1 := Elkies28.K28Z000.datum096.translatedRoot
  t2 := Elkies28.K28Z000.datum097.translatedRoot
  exponent := Elkies28.K28Z000.datum095.exponent
  root0 := Elkies28.K28Z000.datum095.root
  root1 := Elkies28.K28Z000.datum096.root
  root2 := Elkies28.K28Z000.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47512, by decide⟩ ⟨47513, by decide⟩ ⟨47514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141590) = [(47512, 2), (47513, 2), (47514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum095 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum096 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum097 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum095 (mem237 Elkies28.K28Z000.datum095 hm0) ⟨47512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum096 (mem237 Elkies28.K28Z000.datum096 hm1) ⟨47513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum097 (mem237 Elkies28.K28Z000.datum097 hm2) ⟨47514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141590

namespace Row141591
local instance : Fact (Nat.Prime 579521) := ⟨Elkies28.K28Z000.datum099.prime⟩
noncomputable def split : SplitData 579521 where
  t0 := Elkies28.K28Z000.datum099.translatedRoot
  t1 := Elkies28.K28Z000.datum100.translatedRoot
  t2 := Elkies28.K28Z000.datum101.translatedRoot
  exponent := Elkies28.K28Z000.datum099.exponent
  root0 := Elkies28.K28Z000.datum099.root
  root1 := Elkies28.K28Z000.datum100.root
  root2 := Elkies28.K28Z000.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47516, by decide⟩ ⟨47517, by decide⟩ ⟨47518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141591) = [(47516, 2), (47517, 2), (47518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum099 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum100 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum101 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum099 (mem237 Elkies28.K28Z000.datum099 hm0) ⟨47516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum100 (mem237 Elkies28.K28Z000.datum100 hm1) ⟨47517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum101 (mem237 Elkies28.K28Z000.datum101 hm2) ⟨47518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141591

namespace Row141592
local instance : Fact (Nat.Prime 579563) := ⟨Elkies28.K28Z000.datum105.prime⟩
noncomputable def split : SplitData 579563 where
  t0 := Elkies28.K28Z000.datum105.translatedRoot
  t1 := Elkies28.K28Z000.datum106.translatedRoot
  t2 := Elkies28.K28Z000.datum107.translatedRoot
  exponent := Elkies28.K28Z000.datum105.exponent
  root0 := Elkies28.K28Z000.datum105.root
  root1 := Elkies28.K28Z000.datum106.root
  root2 := Elkies28.K28Z000.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47522, by decide⟩ ⟨47523, by decide⟩ ⟨47524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141592) = [(47522, 2), (47523, 2), (47524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum105 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum106 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum107 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum105 (mem237 Elkies28.K28Z000.datum105 hm0) ⟨47522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum106 (mem237 Elkies28.K28Z000.datum106 hm1) ⟨47523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum107 (mem237 Elkies28.K28Z000.datum107 hm2) ⟨47524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141592

namespace Row141593
local instance : Fact (Nat.Prime 579569) := ⟨Elkies28.K28Z000.datum108.prime⟩
noncomputable def split : SplitData 579569 where
  t0 := Elkies28.K28Z000.datum108.translatedRoot
  t1 := Elkies28.K28Z000.datum109.translatedRoot
  t2 := Elkies28.K28Z000.datum110.translatedRoot
  exponent := Elkies28.K28Z000.datum108.exponent
  root0 := Elkies28.K28Z000.datum108.root
  root1 := Elkies28.K28Z000.datum109.root
  root2 := Elkies28.K28Z000.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47525, by decide⟩ ⟨47526, by decide⟩ ⟨47527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141593) = [(47525, 2), (47526, 2), (47527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum108 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum109 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum110 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum108 (mem237 Elkies28.K28Z000.datum108 hm0) ⟨47525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum109 (mem237 Elkies28.K28Z000.datum109 hm1) ⟨47526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum110 (mem237 Elkies28.K28Z000.datum110 hm2) ⟨47527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141593

namespace Row141594
local instance : Fact (Nat.Prime 579571) := ⟨Elkies28.K28Z000.datum111.prime⟩
noncomputable def split : SplitData 579571 where
  t0 := Elkies28.K28Z000.datum111.translatedRoot
  t1 := Elkies28.K28Z000.datum112.translatedRoot
  t2 := Elkies28.K28Z000.datum113.translatedRoot
  exponent := Elkies28.K28Z000.datum111.exponent
  root0 := Elkies28.K28Z000.datum111.root
  root1 := Elkies28.K28Z000.datum112.root
  root2 := Elkies28.K28Z000.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47528, by decide⟩ ⟨47529, by decide⟩ ⟨47530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141594) = [(47528, 2), (47529, 2), (47530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum111 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum112 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum113 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum111 (mem237 Elkies28.K28Z000.datum111 hm0) ⟨47528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum112 (mem237 Elkies28.K28Z000.datum112 hm1) ⟨47529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum113 (mem237 Elkies28.K28Z000.datum113 hm2) ⟨47530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141594

namespace Row141595
local instance : Fact (Nat.Prime 579587) := ⟨Elkies28.K28Z000.datum115.prime⟩
noncomputable def split : SplitData 579587 where
  t0 := Elkies28.K28Z000.datum115.translatedRoot
  t1 := Elkies28.K28Z000.datum116.translatedRoot
  t2 := Elkies28.K28Z000.datum117.translatedRoot
  exponent := Elkies28.K28Z000.datum115.exponent
  root0 := Elkies28.K28Z000.datum115.root
  root1 := Elkies28.K28Z000.datum116.root
  root2 := Elkies28.K28Z000.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47532, by decide⟩ ⟨47533, by decide⟩ ⟨47534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141595) = [(47532, 2), (47533, 2), (47534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum115 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum116 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum117 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum115 (mem237 Elkies28.K28Z000.datum115 hm0) ⟨47532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum116 (mem237 Elkies28.K28Z000.datum116 hm1) ⟨47533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum117 (mem237 Elkies28.K28Z000.datum117 hm2) ⟨47534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141595

namespace Row141596
local instance : Fact (Nat.Prime 579757) := ⟨Elkies28.K28Z000.datum125.prime⟩
noncomputable def split : SplitData 579757 where
  t0 := Elkies28.K28Z000.datum125.translatedRoot
  t1 := Elkies28.K28Z000.datum126.translatedRoot
  t2 := Elkies28.K28Z000.datum127.translatedRoot
  exponent := Elkies28.K28Z000.datum125.exponent
  root0 := Elkies28.K28Z000.datum125.root
  root1 := Elkies28.K28Z000.datum126.root
  root2 := Elkies28.K28Z000.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47542, by decide⟩ ⟨47543, by decide⟩ ⟨47544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141596) = [(47542, 2), (47543, 2), (47544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum125 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum126 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum127 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum125 (mem237 Elkies28.K28Z000.datum125 hm0) ⟨47542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum126 (mem237 Elkies28.K28Z000.datum126 hm1) ⟨47543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum127 (mem237 Elkies28.K28Z000.datum127 hm2) ⟨47544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141596

namespace Row141597
local instance : Fact (Nat.Prime 579809) := ⟨Elkies28.K28Z000.datum129.prime⟩
noncomputable def split : SplitData 579809 where
  t0 := Elkies28.K28Z000.datum129.translatedRoot
  t1 := Elkies28.K28Z000.datum130.translatedRoot
  t2 := Elkies28.K28Z000.datum131.translatedRoot
  exponent := Elkies28.K28Z000.datum129.exponent
  root0 := Elkies28.K28Z000.datum129.root
  root1 := Elkies28.K28Z000.datum130.root
  root2 := Elkies28.K28Z000.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47546, by decide⟩ ⟨47547, by decide⟩ ⟨47548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141597) = [(47546, 2), (47547, 2), (47548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum129 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum130 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum131 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum129 (mem237 Elkies28.K28Z000.datum129 hm0) ⟨47546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum130 (mem237 Elkies28.K28Z000.datum130 hm1) ⟨47547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum131 (mem237 Elkies28.K28Z000.datum131 hm2) ⟨47548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141597

namespace Row141598
local instance : Fact (Nat.Prime 579829) := ⟨Elkies28.K28Z000.datum132.prime⟩
noncomputable def split : SplitData 579829 where
  t0 := Elkies28.K28Z000.datum132.translatedRoot
  t1 := Elkies28.K28Z000.datum133.translatedRoot
  t2 := Elkies28.K28Z000.datum134.translatedRoot
  exponent := Elkies28.K28Z000.datum132.exponent
  root0 := Elkies28.K28Z000.datum132.root
  root1 := Elkies28.K28Z000.datum133.root
  root2 := Elkies28.K28Z000.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47549, by decide⟩ ⟨47550, by decide⟩ ⟨47551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141598) = [(47549, 2), (47550, 2), (47551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum132 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum133 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum134 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum132 (mem237 Elkies28.K28Z000.datum132 hm0) ⟨47549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum133 (mem237 Elkies28.K28Z000.datum133 hm1) ⟨47550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum134 (mem237 Elkies28.K28Z000.datum134 hm2) ⟨47551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141598

namespace Row141599
local instance : Fact (Nat.Prime 579877) := ⟨Elkies28.K28Z000.datum137.prime⟩
noncomputable def split : SplitData 579877 where
  t0 := Elkies28.K28Z000.datum137.translatedRoot
  t1 := Elkies28.K28Z000.datum138.translatedRoot
  t2 := Elkies28.K28Z000.datum139.translatedRoot
  exponent := Elkies28.K28Z000.datum137.exponent
  root0 := Elkies28.K28Z000.datum137.root
  root1 := Elkies28.K28Z000.datum138.root
  root2 := Elkies28.K28Z000.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47554, by decide⟩ ⟨47555, by decide⟩ ⟨47556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141599) = [(47554, 2), (47555, 2), (47556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum137 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum138 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum139 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum137 (mem237 Elkies28.K28Z000.datum137 hm0) ⟨47554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum138 (mem237 Elkies28.K28Z000.datum138 hm1) ⟨47555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum139 (mem237 Elkies28.K28Z000.datum139 hm2) ⟨47556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141599

namespace Row141600
local instance : Fact (Nat.Prime 579949) := ⟨Elkies28.K28Z000.datum141.prime⟩
noncomputable def split : SplitData 579949 where
  t0 := Elkies28.K28Z000.datum141.translatedRoot
  t1 := Elkies28.K28Z000.datum142.translatedRoot
  t2 := Elkies28.K28Z000.datum143.translatedRoot
  exponent := Elkies28.K28Z000.datum141.exponent
  root0 := Elkies28.K28Z000.datum141.root
  root1 := Elkies28.K28Z000.datum142.root
  root2 := Elkies28.K28Z000.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47558, by decide⟩ ⟨47559, by decide⟩ ⟨47560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141600) = [(47558, 2), (47559, 2), (47560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum141 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum142 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum143 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum141 (mem237 Elkies28.K28Z000.datum141 hm0) ⟨47558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum142 (mem237 Elkies28.K28Z000.datum142 hm1) ⟨47559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum143 (mem237 Elkies28.K28Z000.datum143 hm2) ⟨47560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141600

namespace Row141601
local instance : Fact (Nat.Prime 579961) := ⟨Elkies28.K28Z000.datum144.prime⟩
noncomputable def split : SplitData 579961 where
  t0 := Elkies28.K28Z000.datum144.translatedRoot
  t1 := Elkies28.K28Z000.datum145.translatedRoot
  t2 := Elkies28.K28Z000.datum146.translatedRoot
  exponent := Elkies28.K28Z000.datum144.exponent
  root0 := Elkies28.K28Z000.datum144.root
  root1 := Elkies28.K28Z000.datum145.root
  root2 := Elkies28.K28Z000.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47561, by decide⟩ ⟨47562, by decide⟩ ⟨47563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141601) = [(47561, 2), (47562, 2), (47563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum144 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum145 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum146 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum144 (mem237 Elkies28.K28Z000.datum144 hm0) ⟨47561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum145 (mem237 Elkies28.K28Z000.datum145 hm1) ⟨47562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum146 (mem237 Elkies28.K28Z000.datum146 hm2) ⟨47563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141601

namespace Row141602
local instance : Fact (Nat.Prime 579967) := ⟨Elkies28.K28Z000.datum147.prime⟩
noncomputable def split : SplitData 579967 where
  t0 := Elkies28.K28Z000.datum147.translatedRoot
  t1 := Elkies28.K28Z000.datum148.translatedRoot
  t2 := Elkies28.K28Z000.datum149.translatedRoot
  exponent := Elkies28.K28Z000.datum147.exponent
  root0 := Elkies28.K28Z000.datum147.root
  root1 := Elkies28.K28Z000.datum148.root
  root2 := Elkies28.K28Z000.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47564, by decide⟩ ⟨47565, by decide⟩ ⟨47566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141602) = [(47564, 2), (47565, 2), (47566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum147 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum148 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum149 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum147 (mem237 Elkies28.K28Z000.datum147 hm0) ⟨47564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum148 (mem237 Elkies28.K28Z000.datum148 hm1) ⟨47565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum149 (mem237 Elkies28.K28Z000.datum149 hm2) ⟨47566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141602

namespace Row141603
local instance : Fact (Nat.Prime 580079) := ⟨Elkies28.K28Z000.datum155.prime⟩
noncomputable def split : SplitData 580079 where
  t0 := Elkies28.K28Z000.datum155.translatedRoot
  t1 := Elkies28.K28Z000.datum156.translatedRoot
  t2 := Elkies28.K28Z000.datum157.translatedRoot
  exponent := Elkies28.K28Z000.datum155.exponent
  root0 := Elkies28.K28Z000.datum155.root
  root1 := Elkies28.K28Z000.datum156.root
  root2 := Elkies28.K28Z000.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47572, by decide⟩ ⟨47573, by decide⟩ ⟨47574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141603) = [(47572, 2), (47573, 2), (47574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum155 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum156 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum157 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum155 (mem237 Elkies28.K28Z000.datum155 hm0) ⟨47572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum156 (mem237 Elkies28.K28Z000.datum156 hm1) ⟨47573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum157 (mem237 Elkies28.K28Z000.datum157 hm2) ⟨47574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141603

namespace Row141604
local instance : Fact (Nat.Prime 580163) := ⟨Elkies28.K28Z000.datum159.prime⟩
noncomputable def split : SplitData 580163 where
  t0 := Elkies28.K28Z000.datum159.translatedRoot
  t1 := Elkies28.K28Z000.datum160.translatedRoot
  t2 := Elkies28.K28Z000.datum161.translatedRoot
  exponent := Elkies28.K28Z000.datum159.exponent
  root0 := Elkies28.K28Z000.datum159.root
  root1 := Elkies28.K28Z000.datum160.root
  root2 := Elkies28.K28Z000.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47576, by decide⟩ ⟨47577, by decide⟩ ⟨47578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141604) = [(47576, 2), (47577, 2), (47578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum159 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum160 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum161 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum159 (mem237 Elkies28.K28Z000.datum159 hm0) ⟨47576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum160 (mem237 Elkies28.K28Z000.datum160 hm1) ⟨47577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum161 (mem237 Elkies28.K28Z000.datum161 hm2) ⟨47578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141604

namespace Row141605
local instance : Fact (Nat.Prime 580301) := ⟨Elkies28.K28Z000.datum167.prime⟩
noncomputable def split : SplitData 580301 where
  t0 := Elkies28.K28Z000.datum167.translatedRoot
  t1 := Elkies28.K28Z000.datum168.translatedRoot
  t2 := Elkies28.K28Z000.datum169.translatedRoot
  exponent := Elkies28.K28Z000.datum167.exponent
  root0 := Elkies28.K28Z000.datum167.root
  root1 := Elkies28.K28Z000.datum168.root
  root2 := Elkies28.K28Z000.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47584, by decide⟩ ⟨47585, by decide⟩ ⟨47586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141605) = [(47584, 2), (47585, 2), (47586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum167 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum168 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum169 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum167 (mem237 Elkies28.K28Z000.datum167 hm0) ⟨47584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum168 (mem237 Elkies28.K28Z000.datum168 hm1) ⟨47585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum169 (mem237 Elkies28.K28Z000.datum169 hm2) ⟨47586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141605

namespace Row141606
local instance : Fact (Nat.Prime 580303) := ⟨Elkies28.K28Z000.datum170.prime⟩
noncomputable def split : SplitData 580303 where
  t0 := Elkies28.K28Z000.datum170.translatedRoot
  t1 := Elkies28.K28Z000.datum171.translatedRoot
  t2 := Elkies28.K28Z000.datum172.translatedRoot
  exponent := Elkies28.K28Z000.datum170.exponent
  root0 := Elkies28.K28Z000.datum170.root
  root1 := Elkies28.K28Z000.datum171.root
  root2 := Elkies28.K28Z000.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47587, by decide⟩ ⟨47588, by decide⟩ ⟨47589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141606) = [(47587, 2), (47588, 2), (47589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum170 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum171 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum172 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum170 (mem237 Elkies28.K28Z000.datum170 hm0) ⟨47587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum171 (mem237 Elkies28.K28Z000.datum171 hm1) ⟨47588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum172 (mem237 Elkies28.K28Z000.datum172 hm2) ⟨47589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141606

namespace Row141607
local instance : Fact (Nat.Prime 580373) := ⟨Elkies28.K28Z000.datum176.prime⟩
noncomputable def split : SplitData 580373 where
  t0 := Elkies28.K28Z000.datum176.translatedRoot
  t1 := Elkies28.K28Z000.datum177.translatedRoot
  t2 := Elkies28.K28Z000.datum178.translatedRoot
  exponent := Elkies28.K28Z000.datum176.exponent
  root0 := Elkies28.K28Z000.datum176.root
  root1 := Elkies28.K28Z000.datum177.root
  root2 := Elkies28.K28Z000.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47593, by decide⟩ ⟨47594, by decide⟩ ⟨47595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141607) = [(47593, 2), (47594, 2), (47595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum176 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum177 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum178 ∈ Elkies28.K28C237.rawData := by simp [Elkies28.K28C237.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum176 (mem237 Elkies28.K28Z000.datum176 hm0) ⟨47593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum177 (mem237 Elkies28.K28Z000.datum177 hm1) ⟨47594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum178 (mem237 Elkies28.K28Z000.datum178 hm2) ⟨47595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141607

namespace Row141608
local instance : Fact (Nat.Prime 580513) := ⟨Elkies28.K28Z000.datum183.prime⟩
noncomputable def split : SplitData 580513 where
  t0 := Elkies28.K28Z000.datum183.translatedRoot
  t1 := Elkies28.K28Z000.datum184.translatedRoot
  t2 := Elkies28.K28Z000.datum185.translatedRoot
  exponent := Elkies28.K28Z000.datum183.exponent
  root0 := Elkies28.K28Z000.datum183.root
  root1 := Elkies28.K28Z000.datum184.root
  root2 := Elkies28.K28Z000.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47600, by decide⟩ ⟨47601, by decide⟩ ⟨47602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141608) = [(47600, 2), (47601, 2), (47602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum183 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum184 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum185 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum183 (mem238 Elkies28.K28Z000.datum183 hm0) ⟨47600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum184 (mem238 Elkies28.K28Z000.datum184 hm1) ⟨47601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum185 (mem238 Elkies28.K28Z000.datum185 hm2) ⟨47602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141608

namespace Row141609
local instance : Fact (Nat.Prime 580607) := ⟨Elkies28.K28Z000.datum188.prime⟩
noncomputable def split : SplitData 580607 where
  t0 := Elkies28.K28Z000.datum188.translatedRoot
  t1 := Elkies28.K28Z000.datum189.translatedRoot
  t2 := Elkies28.K28Z000.datum190.translatedRoot
  exponent := Elkies28.K28Z000.datum188.exponent
  root0 := Elkies28.K28Z000.datum188.root
  root1 := Elkies28.K28Z000.datum189.root
  root2 := Elkies28.K28Z000.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47605, by decide⟩ ⟨47606, by decide⟩ ⟨47607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141609) = [(47605, 2), (47606, 2), (47607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum188 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum189 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum190 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum188 (mem238 Elkies28.K28Z000.datum188 hm0) ⟨47605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum189 (mem238 Elkies28.K28Z000.datum189 hm1) ⟨47606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum190 (mem238 Elkies28.K28Z000.datum190 hm2) ⟨47607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141609

namespace Row141610
local instance : Fact (Nat.Prime 580673) := ⟨Elkies28.K28Z000.datum196.prime⟩
noncomputable def split : SplitData 580673 where
  t0 := Elkies28.K28Z000.datum196.translatedRoot
  t1 := Elkies28.K28Z000.datum197.translatedRoot
  t2 := Elkies28.K28Z000.datum198.translatedRoot
  exponent := Elkies28.K28Z000.datum196.exponent
  root0 := Elkies28.K28Z000.datum196.root
  root1 := Elkies28.K28Z000.datum197.root
  root2 := Elkies28.K28Z000.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47613, by decide⟩ ⟨47614, by decide⟩ ⟨47615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141610) = [(47613, 2), (47614, 2), (47615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum196 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum197 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum198 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum196 (mem238 Elkies28.K28Z000.datum196 hm0) ⟨47613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum197 (mem238 Elkies28.K28Z000.datum197 hm1) ⟨47614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum198 (mem238 Elkies28.K28Z000.datum198 hm2) ⟨47615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141610

namespace Row141611
local instance : Fact (Nat.Prime 580813) := ⟨Elkies28.K28Z000.datum205.prime⟩
noncomputable def split : SplitData 580813 where
  t0 := Elkies28.K28Z000.datum205.translatedRoot
  t1 := Elkies28.K28Z000.datum206.translatedRoot
  t2 := Elkies28.K28Z000.datum207.translatedRoot
  exponent := Elkies28.K28Z000.datum205.exponent
  root0 := Elkies28.K28Z000.datum205.root
  root1 := Elkies28.K28Z000.datum206.root
  root2 := Elkies28.K28Z000.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47622, by decide⟩ ⟨47623, by decide⟩ ⟨47624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141611) = [(47622, 2), (47623, 2), (47624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum205 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum206 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum207 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum205 (mem238 Elkies28.K28Z000.datum205 hm0) ⟨47622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum206 (mem238 Elkies28.K28Z000.datum206 hm1) ⟨47623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum207 (mem238 Elkies28.K28Z000.datum207 hm2) ⟨47624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141611

namespace Row141612
local instance : Fact (Nat.Prime 580891) := ⟨Elkies28.K28Z000.datum210.prime⟩
noncomputable def split : SplitData 580891 where
  t0 := Elkies28.K28Z000.datum210.translatedRoot
  t1 := Elkies28.K28Z000.datum211.translatedRoot
  t2 := Elkies28.K28Z000.datum212.translatedRoot
  exponent := Elkies28.K28Z000.datum210.exponent
  root0 := Elkies28.K28Z000.datum210.root
  root1 := Elkies28.K28Z000.datum211.root
  root2 := Elkies28.K28Z000.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47627, by decide⟩ ⟨47628, by decide⟩ ⟨47629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141612) = [(47627, 2), (47628, 2), (47629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum210 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum211 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum212 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum210 (mem238 Elkies28.K28Z000.datum210 hm0) ⟨47627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum211 (mem238 Elkies28.K28Z000.datum211 hm1) ⟨47628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum212 (mem238 Elkies28.K28Z000.datum212 hm2) ⟨47629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141612

namespace Row141613
local instance : Fact (Nat.Prime 581069) := ⟨Elkies28.K28Z000.datum221.prime⟩
noncomputable def split : SplitData 581069 where
  t0 := Elkies28.K28Z000.datum221.translatedRoot
  t1 := Elkies28.K28Z000.datum222.translatedRoot
  t2 := Elkies28.K28Z000.datum223.translatedRoot
  exponent := Elkies28.K28Z000.datum221.exponent
  root0 := Elkies28.K28Z000.datum221.root
  root1 := Elkies28.K28Z000.datum222.root
  root2 := Elkies28.K28Z000.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47638, by decide⟩ ⟨47639, by decide⟩ ⟨47640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141613) = [(47638, 2), (47639, 2), (47640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum221 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum222 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum223 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum221 (mem238 Elkies28.K28Z000.datum221 hm0) ⟨47638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum222 (mem238 Elkies28.K28Z000.datum222 hm1) ⟨47639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum223 (mem238 Elkies28.K28Z000.datum223 hm2) ⟨47640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141613

namespace Row141614
local instance : Fact (Nat.Prime 581071) := ⟨Elkies28.K28Z000.datum224.prime⟩
noncomputable def split : SplitData 581071 where
  t0 := Elkies28.K28Z000.datum224.translatedRoot
  t1 := Elkies28.K28Z000.datum225.translatedRoot
  t2 := Elkies28.K28Z000.datum226.translatedRoot
  exponent := Elkies28.K28Z000.datum224.exponent
  root0 := Elkies28.K28Z000.datum224.root
  root1 := Elkies28.K28Z000.datum225.root
  root2 := Elkies28.K28Z000.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47641, by decide⟩ ⟨47642, by decide⟩ ⟨47643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141614) = [(47641, 2), (47642, 2), (47643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum224 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum225 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum226 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum224 (mem238 Elkies28.K28Z000.datum224 hm0) ⟨47641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum225 (mem238 Elkies28.K28Z000.datum225 hm1) ⟨47642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum226 (mem238 Elkies28.K28Z000.datum226 hm2) ⟨47643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141614

namespace Row141615
local instance : Fact (Nat.Prime 581143) := ⟨Elkies28.K28Z000.datum230.prime⟩
noncomputable def split : SplitData 581143 where
  t0 := Elkies28.K28Z000.datum230.translatedRoot
  t1 := Elkies28.K28Z000.datum231.translatedRoot
  t2 := Elkies28.K28Z000.datum232.translatedRoot
  exponent := Elkies28.K28Z000.datum230.exponent
  root0 := Elkies28.K28Z000.datum230.root
  root1 := Elkies28.K28Z000.datum231.root
  root2 := Elkies28.K28Z000.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47647, by decide⟩ ⟨47648, by decide⟩ ⟨47649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141615) = [(47647, 2), (47648, 2), (47649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum230 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum231 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum232 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum230 (mem238 Elkies28.K28Z000.datum230 hm0) ⟨47647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum231 (mem238 Elkies28.K28Z000.datum231 hm1) ⟨47648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum232 (mem238 Elkies28.K28Z000.datum232 hm2) ⟨47649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141615

namespace Row141616
local instance : Fact (Nat.Prime 581197) := ⟨Elkies28.K28Z000.datum237.prime⟩
noncomputable def split : SplitData 581197 where
  t0 := Elkies28.K28Z000.datum237.translatedRoot
  t1 := Elkies28.K28Z000.datum238.translatedRoot
  t2 := Elkies28.K28Z000.datum239.translatedRoot
  exponent := Elkies28.K28Z000.datum237.exponent
  root0 := Elkies28.K28Z000.datum237.root
  root1 := Elkies28.K28Z000.datum238.root
  root2 := Elkies28.K28Z000.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47654, by decide⟩ ⟨47655, by decide⟩ ⟨47656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141616) = [(47654, 2), (47655, 2), (47656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum237 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum238 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum239 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum237 (mem238 Elkies28.K28Z000.datum237 hm0) ⟨47654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum238 (mem238 Elkies28.K28Z000.datum238 hm1) ⟨47655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum239 (mem238 Elkies28.K28Z000.datum239 hm2) ⟨47656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141616

namespace Row141617
local instance : Fact (Nat.Prime 581237) := ⟨Elkies28.K28Z000.datum241.prime⟩
noncomputable def split : SplitData 581237 where
  t0 := Elkies28.K28Z000.datum241.translatedRoot
  t1 := Elkies28.K28Z000.datum242.translatedRoot
  t2 := Elkies28.K28Z000.datum243.translatedRoot
  exponent := Elkies28.K28Z000.datum241.exponent
  root0 := Elkies28.K28Z000.datum241.root
  root1 := Elkies28.K28Z000.datum242.root
  root2 := Elkies28.K28Z000.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47658, by decide⟩ ⟨47659, by decide⟩ ⟨47660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141617) = [(47658, 2), (47659, 2), (47660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum241 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum242 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum243 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum241 (mem238 Elkies28.K28Z000.datum241 hm0) ⟨47658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum242 (mem238 Elkies28.K28Z000.datum242 hm1) ⟨47659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum243 (mem238 Elkies28.K28Z000.datum243 hm2) ⟨47660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141617

namespace Row141618
local instance : Fact (Nat.Prime 581411) := ⟨Elkies28.K28Z000.datum253.prime⟩
noncomputable def split : SplitData 581411 where
  t0 := Elkies28.K28Z000.datum253.translatedRoot
  t1 := Elkies28.K28Z000.datum254.translatedRoot
  t2 := Elkies28.K28Z000.datum255.translatedRoot
  exponent := Elkies28.K28Z000.datum253.exponent
  root0 := Elkies28.K28Z000.datum253.root
  root1 := Elkies28.K28Z000.datum254.root
  root2 := Elkies28.K28Z000.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47670, by decide⟩ ⟨47671, by decide⟩ ⟨47672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141618) = [(47670, 2), (47671, 2), (47672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum253 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum254 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum255 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum253 (mem238 Elkies28.K28Z000.datum253 hm0) ⟨47670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum254 (mem238 Elkies28.K28Z000.datum254 hm1) ⟨47671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum255 (mem238 Elkies28.K28Z000.datum255 hm2) ⟨47672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141618

namespace Row141619
local instance : Fact (Nat.Prime 581443) := ⟨Elkies28.K28Z000.datum257.prime⟩
noncomputable def split : SplitData 581443 where
  t0 := Elkies28.K28Z000.datum257.translatedRoot
  t1 := Elkies28.K28Z000.datum258.translatedRoot
  t2 := Elkies28.K28Z000.datum259.translatedRoot
  exponent := Elkies28.K28Z000.datum257.exponent
  root0 := Elkies28.K28Z000.datum257.root
  root1 := Elkies28.K28Z000.datum258.root
  root2 := Elkies28.K28Z000.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47674, by decide⟩ ⟨47675, by decide⟩ ⟨47676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141619) = [(47674, 2), (47675, 2), (47676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum257 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum258 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum259 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum257 (mem238 Elkies28.K28Z000.datum257 hm0) ⟨47674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum258 (mem238 Elkies28.K28Z000.datum258 hm1) ⟨47675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum259 (mem238 Elkies28.K28Z000.datum259 hm2) ⟨47676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141619

namespace Row141620
local instance : Fact (Nat.Prime 581753) := ⟨Elkies28.K28Z000.datum276.prime⟩
noncomputable def split : SplitData 581753 where
  t0 := Elkies28.K28Z000.datum276.translatedRoot
  t1 := Elkies28.K28Z000.datum277.translatedRoot
  t2 := Elkies28.K28Z000.datum278.translatedRoot
  exponent := Elkies28.K28Z000.datum276.exponent
  root0 := Elkies28.K28Z000.datum276.root
  root1 := Elkies28.K28Z000.datum277.root
  root2 := Elkies28.K28Z000.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47693, by decide⟩ ⟨47694, by decide⟩ ⟨47695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141620) = [(47693, 2), (47694, 2), (47695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum276 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum277 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum278 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum276 (mem238 Elkies28.K28Z000.datum276 hm0) ⟨47693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum277 (mem238 Elkies28.K28Z000.datum277 hm1) ⟨47694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum278 (mem238 Elkies28.K28Z000.datum278 hm2) ⟨47695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141620

namespace Row141621
local instance : Fact (Nat.Prime 581767) := ⟨Elkies28.K28Z000.datum279.prime⟩
noncomputable def split : SplitData 581767 where
  t0 := Elkies28.K28Z000.datum279.translatedRoot
  t1 := Elkies28.K28Z000.datum280.translatedRoot
  t2 := Elkies28.K28Z000.datum281.translatedRoot
  exponent := Elkies28.K28Z000.datum279.exponent
  root0 := Elkies28.K28Z000.datum279.root
  root1 := Elkies28.K28Z000.datum280.root
  root2 := Elkies28.K28Z000.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47696, by decide⟩ ⟨47697, by decide⟩ ⟨47698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141621) = [(47696, 2), (47697, 2), (47698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum279 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum280 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum281 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum279 (mem238 Elkies28.K28Z000.datum279 hm0) ⟨47696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum280 (mem238 Elkies28.K28Z000.datum280 hm1) ⟨47697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum281 (mem238 Elkies28.K28Z000.datum281 hm2) ⟨47698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141621

namespace Row141622
local instance : Fact (Nat.Prime 581891) := ⟨Elkies28.K28Z000.datum287.prime⟩
noncomputable def split : SplitData 581891 where
  t0 := Elkies28.K28Z000.datum287.translatedRoot
  t1 := Elkies28.K28Z000.datum288.translatedRoot
  t2 := Elkies28.K28Z000.datum289.translatedRoot
  exponent := Elkies28.K28Z000.datum287.exponent
  root0 := Elkies28.K28Z000.datum287.root
  root1 := Elkies28.K28Z000.datum288.root
  root2 := Elkies28.K28Z000.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47704, by decide⟩ ⟨47705, by decide⟩ ⟨47706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141622) = [(47704, 2), (47705, 2), (47706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum287 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum288 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum289 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum287 (mem238 Elkies28.K28Z000.datum287 hm0) ⟨47704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum288 (mem238 Elkies28.K28Z000.datum288 hm1) ⟨47705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum289 (mem238 Elkies28.K28Z000.datum289 hm2) ⟨47706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141622

namespace Row141623
local instance : Fact (Nat.Prime 581909) := ⟨Elkies28.K28Z000.datum290.prime⟩
noncomputable def split : SplitData 581909 where
  t0 := Elkies28.K28Z000.datum290.translatedRoot
  t1 := Elkies28.K28Z000.datum291.translatedRoot
  t2 := Elkies28.K28Z000.datum292.translatedRoot
  exponent := Elkies28.K28Z000.datum290.exponent
  root0 := Elkies28.K28Z000.datum290.root
  root1 := Elkies28.K28Z000.datum291.root
  root2 := Elkies28.K28Z000.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47707, by decide⟩ ⟨47708, by decide⟩ ⟨47709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141623) = [(47707, 2), (47708, 2), (47709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum290 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum291 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum292 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum290 (mem238 Elkies28.K28Z000.datum290 hm0) ⟨47707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum291 (mem238 Elkies28.K28Z000.datum291 hm1) ⟨47708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum292 (mem238 Elkies28.K28Z000.datum292 hm2) ⟨47709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141623

namespace Row141624
local instance : Fact (Nat.Prime 582031) := ⟨Elkies28.K28Z000.datum298.prime⟩
noncomputable def split : SplitData 582031 where
  t0 := Elkies28.K28Z000.datum298.translatedRoot
  t1 := Elkies28.K28Z000.datum299.translatedRoot
  t2 := Elkies28.K28Z000.datum300.translatedRoot
  exponent := Elkies28.K28Z000.datum298.exponent
  root0 := Elkies28.K28Z000.datum298.root
  root1 := Elkies28.K28Z000.datum299.root
  root2 := Elkies28.K28Z000.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47715, by decide⟩ ⟨47716, by decide⟩ ⟨47717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141624) = [(47715, 2), (47716, 2), (47717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum298 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum299 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum300 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum298 (mem238 Elkies28.K28Z000.datum298 hm0) ⟨47715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum299 (mem238 Elkies28.K28Z000.datum299 hm1) ⟨47716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum300 (mem238 Elkies28.K28Z000.datum300 hm2) ⟨47717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141624

namespace Row141625
local instance : Fact (Nat.Prime 582119) := ⟨Elkies28.K28Z000.datum303.prime⟩
noncomputable def split : SplitData 582119 where
  t0 := Elkies28.K28Z000.datum303.translatedRoot
  t1 := Elkies28.K28Z000.datum304.translatedRoot
  t2 := Elkies28.K28Z000.datum305.translatedRoot
  exponent := Elkies28.K28Z000.datum303.exponent
  root0 := Elkies28.K28Z000.datum303.root
  root1 := Elkies28.K28Z000.datum304.root
  root2 := Elkies28.K28Z000.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47720, by decide⟩ ⟨47721, by decide⟩ ⟨47722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141625) = [(47720, 2), (47721, 2), (47722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum303 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum304 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum305 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum303 (mem238 Elkies28.K28Z000.datum303 hm0) ⟨47720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum304 (mem238 Elkies28.K28Z000.datum304 hm1) ⟨47721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum305 (mem238 Elkies28.K28Z000.datum305 hm2) ⟨47722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141625

namespace Row141626
local instance : Fact (Nat.Prime 582137) := ⟨Elkies28.K28Z000.datum306.prime⟩
noncomputable def split : SplitData 582137 where
  t0 := Elkies28.K28Z000.datum306.translatedRoot
  t1 := Elkies28.K28Z000.datum307.translatedRoot
  t2 := Elkies28.K28Z000.datum308.translatedRoot
  exponent := Elkies28.K28Z000.datum306.exponent
  root0 := Elkies28.K28Z000.datum306.root
  root1 := Elkies28.K28Z000.datum307.root
  root2 := Elkies28.K28Z000.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47723, by decide⟩ ⟨47724, by decide⟩ ⟨47725, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141626) = [(47723, 2), (47724, 2), (47725, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum306 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum307 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum308 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum306 (mem238 Elkies28.K28Z000.datum306 hm0) ⟨47723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum307 (mem238 Elkies28.K28Z000.datum307 hm1) ⟨47724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum308 (mem238 Elkies28.K28Z000.datum308 hm2) ⟨47725, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141626

namespace Row141627
local instance : Fact (Nat.Prime 582139) := ⟨Elkies28.K28Z000.datum309.prime⟩
noncomputable def split : SplitData 582139 where
  t0 := Elkies28.K28Z000.datum309.translatedRoot
  t1 := Elkies28.K28Z000.datum310.translatedRoot
  t2 := Elkies28.K28Z000.datum311.translatedRoot
  exponent := Elkies28.K28Z000.datum309.exponent
  root0 := Elkies28.K28Z000.datum309.root
  root1 := Elkies28.K28Z000.datum310.root
  root2 := Elkies28.K28Z000.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47726, by decide⟩ ⟨47727, by decide⟩ ⟨47728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141627) = [(47726, 2), (47727, 2), (47728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum309 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum310 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum311 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum309 (mem238 Elkies28.K28Z000.datum309 hm0) ⟨47726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum310 (mem238 Elkies28.K28Z000.datum310 hm1) ⟨47727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum311 (mem238 Elkies28.K28Z000.datum311 hm2) ⟨47728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141627

namespace Row141628
local instance : Fact (Nat.Prime 582161) := ⟨Elkies28.K28Z000.datum312.prime⟩
noncomputable def split : SplitData 582161 where
  t0 := Elkies28.K28Z000.datum312.translatedRoot
  t1 := Elkies28.K28Z000.datum313.translatedRoot
  t2 := Elkies28.K28Z000.datum314.translatedRoot
  exponent := Elkies28.K28Z000.datum312.exponent
  root0 := Elkies28.K28Z000.datum312.root
  root1 := Elkies28.K28Z000.datum313.root
  root2 := Elkies28.K28Z000.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47729, by decide⟩ ⟨47730, by decide⟩ ⟨47731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141628) = [(47729, 2), (47730, 2), (47731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum312 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum313 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum314 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum312 (mem238 Elkies28.K28Z000.datum312 hm0) ⟨47729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum313 (mem238 Elkies28.K28Z000.datum313 hm1) ⟨47730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum314 (mem238 Elkies28.K28Z000.datum314 hm2) ⟨47731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141628

namespace Row141629
local instance : Fact (Nat.Prime 582221) := ⟨Elkies28.K28Z000.datum317.prime⟩
noncomputable def split : SplitData 582221 where
  t0 := Elkies28.K28Z000.datum317.translatedRoot
  t1 := Elkies28.K28Z000.datum318.translatedRoot
  t2 := Elkies28.K28Z000.datum319.translatedRoot
  exponent := Elkies28.K28Z000.datum317.exponent
  root0 := Elkies28.K28Z000.datum317.root
  root1 := Elkies28.K28Z000.datum318.root
  root2 := Elkies28.K28Z000.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47734, by decide⟩ ⟨47735, by decide⟩ ⟨47736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141629) = [(47734, 2), (47735, 2), (47736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum317 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum318 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum319 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum317 (mem238 Elkies28.K28Z000.datum317 hm0) ⟨47734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum318 (mem238 Elkies28.K28Z000.datum318 hm1) ⟨47735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum319 (mem238 Elkies28.K28Z000.datum319 hm2) ⟨47736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141629

namespace Row141630
local instance : Fact (Nat.Prime 582223) := ⟨Elkies28.K28Z000.datum320.prime⟩
noncomputable def split : SplitData 582223 where
  t0 := Elkies28.K28Z000.datum320.translatedRoot
  t1 := Elkies28.K28Z000.datum321.translatedRoot
  t2 := Elkies28.K28Z000.datum322.translatedRoot
  exponent := Elkies28.K28Z000.datum320.exponent
  root0 := Elkies28.K28Z000.datum320.root
  root1 := Elkies28.K28Z000.datum321.root
  root2 := Elkies28.K28Z000.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47737, by decide⟩ ⟨47738, by decide⟩ ⟨47739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141630) = [(47737, 2), (47738, 2), (47739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum320 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum321 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum322 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum320 (mem238 Elkies28.K28Z000.datum320 hm0) ⟨47737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum321 (mem238 Elkies28.K28Z000.datum321 hm1) ⟨47738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum322 (mem238 Elkies28.K28Z000.datum322 hm2) ⟨47739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141630

namespace Row141631
local instance : Fact (Nat.Prime 582227) := ⟨Elkies28.K28Z000.datum323.prime⟩
noncomputable def split : SplitData 582227 where
  t0 := Elkies28.K28Z000.datum323.translatedRoot
  t1 := Elkies28.K28Z000.datum324.translatedRoot
  t2 := Elkies28.K28Z000.datum325.translatedRoot
  exponent := Elkies28.K28Z000.datum323.exponent
  root0 := Elkies28.K28Z000.datum323.root
  root1 := Elkies28.K28Z000.datum324.root
  root2 := Elkies28.K28Z000.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47740, by decide⟩ ⟨47741, by decide⟩ ⟨47742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141631) = [(47740, 2), (47741, 2), (47742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum323 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum324 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum325 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum323 (mem238 Elkies28.K28Z000.datum323 hm0) ⟨47740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum324 (mem238 Elkies28.K28Z000.datum324 hm1) ⟨47741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum325 (mem238 Elkies28.K28Z000.datum325 hm2) ⟨47742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141631

namespace Row141632
local instance : Fact (Nat.Prime 582433) := ⟨Elkies28.K28Z000.datum329.prime⟩
noncomputable def split : SplitData 582433 where
  t0 := Elkies28.K28Z000.datum329.translatedRoot
  t1 := Elkies28.K28Z000.datum330.translatedRoot
  t2 := Elkies28.K28Z000.datum331.translatedRoot
  exponent := Elkies28.K28Z000.datum329.exponent
  root0 := Elkies28.K28Z000.datum329.root
  root1 := Elkies28.K28Z000.datum330.root
  root2 := Elkies28.K28Z000.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47746, by decide⟩ ⟨47747, by decide⟩ ⟨47748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141632) = [(47746, 2), (47747, 2), (47748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum329 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum330 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum331 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum329 (mem238 Elkies28.K28Z000.datum329 hm0) ⟨47746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum330 (mem238 Elkies28.K28Z000.datum330 hm1) ⟨47747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum331 (mem238 Elkies28.K28Z000.datum331 hm2) ⟨47748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141632

namespace Row141633
local instance : Fact (Nat.Prime 582551) := ⟨Elkies28.K28Z000.datum338.prime⟩
noncomputable def split : SplitData 582551 where
  t0 := Elkies28.K28Z000.datum338.translatedRoot
  t1 := Elkies28.K28Z000.datum339.translatedRoot
  t2 := Elkies28.K28Z000.datum340.translatedRoot
  exponent := Elkies28.K28Z000.datum338.exponent
  root0 := Elkies28.K28Z000.datum338.root
  root1 := Elkies28.K28Z000.datum339.root
  root2 := Elkies28.K28Z000.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47755, by decide⟩ ⟨47756, by decide⟩ ⟨47757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141633) = [(47755, 2), (47756, 2), (47757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum338 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum339 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum340 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum338 (mem238 Elkies28.K28Z000.datum338 hm0) ⟨47755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum339 (mem238 Elkies28.K28Z000.datum339 hm1) ⟨47756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum340 (mem238 Elkies28.K28Z000.datum340 hm2) ⟨47757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141633

namespace Row141634
local instance : Fact (Nat.Prime 582721) := ⟨Elkies28.K28Z000.datum347.prime⟩
noncomputable def split : SplitData 582721 where
  t0 := Elkies28.K28Z000.datum347.translatedRoot
  t1 := Elkies28.K28Z000.datum348.translatedRoot
  t2 := Elkies28.K28Z000.datum349.translatedRoot
  exponent := Elkies28.K28Z000.datum347.exponent
  root0 := Elkies28.K28Z000.datum347.root
  root1 := Elkies28.K28Z000.datum348.root
  root2 := Elkies28.K28Z000.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47764, by decide⟩ ⟨47765, by decide⟩ ⟨47766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141634) = [(47764, 2), (47765, 2), (47766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum347 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum348 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum349 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum347 (mem238 Elkies28.K28Z000.datum347 hm0) ⟨47764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum348 (mem238 Elkies28.K28Z000.datum348 hm1) ⟨47765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum349 (mem238 Elkies28.K28Z000.datum349 hm2) ⟨47766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141634

namespace Row141635
local instance : Fact (Nat.Prime 582727) := ⟨Elkies28.K28Z000.datum350.prime⟩
noncomputable def split : SplitData 582727 where
  t0 := Elkies28.K28Z000.datum350.translatedRoot
  t1 := Elkies28.K28Z000.datum351.translatedRoot
  t2 := Elkies28.K28Z000.datum352.translatedRoot
  exponent := Elkies28.K28Z000.datum350.exponent
  root0 := Elkies28.K28Z000.datum350.root
  root1 := Elkies28.K28Z000.datum351.root
  root2 := Elkies28.K28Z000.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47767, by decide⟩ ⟨47768, by decide⟩ ⟨47769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141635) = [(47767, 2), (47768, 2), (47769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum350 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum351 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum352 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum350 (mem238 Elkies28.K28Z000.datum350 hm0) ⟨47767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum351 (mem238 Elkies28.K28Z000.datum351 hm1) ⟨47768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum352 (mem238 Elkies28.K28Z000.datum352 hm2) ⟨47769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141635

namespace Row141636
local instance : Fact (Nat.Prime 582731) := ⟨Elkies28.K28Z000.datum353.prime⟩
noncomputable def split : SplitData 582731 where
  t0 := Elkies28.K28Z000.datum353.translatedRoot
  t1 := Elkies28.K28Z000.datum354.translatedRoot
  t2 := Elkies28.K28Z000.datum355.translatedRoot
  exponent := Elkies28.K28Z000.datum353.exponent
  root0 := Elkies28.K28Z000.datum353.root
  root1 := Elkies28.K28Z000.datum354.root
  root2 := Elkies28.K28Z000.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47770, by decide⟩ ⟨47771, by decide⟩ ⟨47772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141636) = [(47770, 2), (47771, 2), (47772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum353 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum354 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum355 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum353 (mem238 Elkies28.K28Z000.datum353 hm0) ⟨47770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum354 (mem238 Elkies28.K28Z000.datum354 hm1) ⟨47771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum355 (mem238 Elkies28.K28Z000.datum355 hm2) ⟨47772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141636

namespace Row141637
local instance : Fact (Nat.Prime 582773) := ⟨Elkies28.K28Z000.datum357.prime⟩
noncomputable def split : SplitData 582773 where
  t0 := Elkies28.K28Z000.datum357.translatedRoot
  t1 := Elkies28.K28Z000.datum358.translatedRoot
  t2 := Elkies28.K28Z000.datum359.translatedRoot
  exponent := Elkies28.K28Z000.datum357.exponent
  root0 := Elkies28.K28Z000.datum357.root
  root1 := Elkies28.K28Z000.datum358.root
  root2 := Elkies28.K28Z000.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47774, by decide⟩ ⟨47775, by decide⟩ ⟨47776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141637) = [(47774, 2), (47775, 2), (47776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum357 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum358 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum359 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum357 (mem238 Elkies28.K28Z000.datum357 hm0) ⟨47774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum358 (mem238 Elkies28.K28Z000.datum358 hm1) ⟨47775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum359 (mem238 Elkies28.K28Z000.datum359 hm2) ⟨47776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141637

namespace Row141638
local instance : Fact (Nat.Prime 582949) := ⟨Elkies28.K28Z000.datum366.prime⟩
noncomputable def split : SplitData 582949 where
  t0 := Elkies28.K28Z000.datum366.translatedRoot
  t1 := Elkies28.K28Z000.datum367.translatedRoot
  t2 := Elkies28.K28Z000.datum368.translatedRoot
  exponent := Elkies28.K28Z000.datum366.exponent
  root0 := Elkies28.K28Z000.datum366.root
  root1 := Elkies28.K28Z000.datum367.root
  root2 := Elkies28.K28Z000.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47783, by decide⟩ ⟨47784, by decide⟩ ⟨47785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141638) = [(47783, 2), (47784, 2), (47785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum366 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum367 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum368 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum366 (mem238 Elkies28.K28Z000.datum366 hm0) ⟨47783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum367 (mem238 Elkies28.K28Z000.datum367 hm1) ⟨47784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum368 (mem238 Elkies28.K28Z000.datum368 hm2) ⟨47785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141638

namespace Row141639
local instance : Fact (Nat.Prime 582961) := ⟨Elkies28.K28Z000.datum369.prime⟩
noncomputable def split : SplitData 582961 where
  t0 := Elkies28.K28Z000.datum369.translatedRoot
  t1 := Elkies28.K28Z000.datum370.translatedRoot
  t2 := Elkies28.K28Z000.datum371.translatedRoot
  exponent := Elkies28.K28Z000.datum369.exponent
  root0 := Elkies28.K28Z000.datum369.root
  root1 := Elkies28.K28Z000.datum370.root
  root2 := Elkies28.K28Z000.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47786, by decide⟩ ⟨47787, by decide⟩ ⟨47788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141639) = [(47786, 2), (47787, 2), (47788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum369 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum370 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum371 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum369 (mem238 Elkies28.K28Z000.datum369 hm0) ⟨47786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum370 (mem238 Elkies28.K28Z000.datum370 hm1) ⟨47787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum371 (mem238 Elkies28.K28Z000.datum371 hm2) ⟨47788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141639

namespace Row141640
local instance : Fact (Nat.Prime 582983) := ⟨Elkies28.K28Z000.datum372.prime⟩
noncomputable def split : SplitData 582983 where
  t0 := Elkies28.K28Z000.datum372.translatedRoot
  t1 := Elkies28.K28Z000.datum373.translatedRoot
  t2 := Elkies28.K28Z000.datum374.translatedRoot
  exponent := Elkies28.K28Z000.datum372.exponent
  root0 := Elkies28.K28Z000.datum372.root
  root1 := Elkies28.K28Z000.datum373.root
  root2 := Elkies28.K28Z000.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47789, by decide⟩ ⟨47790, by decide⟩ ⟨47791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141640) = [(47789, 2), (47790, 2), (47791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum372 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum373 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum374 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum372 (mem238 Elkies28.K28Z000.datum372 hm0) ⟨47789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum373 (mem238 Elkies28.K28Z000.datum373 hm1) ⟨47790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum374 (mem238 Elkies28.K28Z000.datum374 hm2) ⟨47791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141640

namespace Row141641
local instance : Fact (Nat.Prime 583069) := ⟨Elkies28.K28Z000.datum379.prime⟩
noncomputable def split : SplitData 583069 where
  t0 := Elkies28.K28Z000.datum379.translatedRoot
  t1 := Elkies28.K28Z000.datum380.translatedRoot
  t2 := Elkies28.K28Z000.datum381.translatedRoot
  exponent := Elkies28.K28Z000.datum379.exponent
  root0 := Elkies28.K28Z000.datum379.root
  root1 := Elkies28.K28Z000.datum380.root
  root2 := Elkies28.K28Z000.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47796, by decide⟩ ⟨47797, by decide⟩ ⟨47798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141641) = [(47796, 2), (47797, 2), (47798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum379 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum380 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum381 ∈ Elkies28.K28C238.rawData := by simp [Elkies28.K28C238.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum379 (mem238 Elkies28.K28Z000.datum379 hm0) ⟨47796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum380 (mem238 Elkies28.K28Z000.datum380 hm1) ⟨47797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum381 (mem238 Elkies28.K28Z000.datum381 hm2) ⟨47798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141641

namespace Row141642
local instance : Fact (Nat.Prime 583153) := ⟨Elkies28.K28Z000.datum384.prime⟩
noncomputable def split : SplitData 583153 where
  t0 := Elkies28.K28Z000.datum384.translatedRoot
  t1 := Elkies28.K28Z000.datum385.translatedRoot
  t2 := Elkies28.K28Z000.datum386.translatedRoot
  exponent := Elkies28.K28Z000.datum384.exponent
  root0 := Elkies28.K28Z000.datum384.root
  root1 := Elkies28.K28Z000.datum385.root
  root2 := Elkies28.K28Z000.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47801, by decide⟩ ⟨47802, by decide⟩ ⟨47803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141642) = [(47801, 2), (47802, 2), (47803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum384 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum385 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum386 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum384 (mem239 Elkies28.K28Z000.datum384 hm0) ⟨47801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum385 (mem239 Elkies28.K28Z000.datum385 hm1) ⟨47802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum386 (mem239 Elkies28.K28Z000.datum386 hm2) ⟨47803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141642

namespace Row141643
local instance : Fact (Nat.Prime 583367) := ⟨Elkies28.K28Z000.datum395.prime⟩
noncomputable def split : SplitData 583367 where
  t0 := Elkies28.K28Z000.datum395.translatedRoot
  t1 := Elkies28.K28Z000.datum396.translatedRoot
  t2 := Elkies28.K28Z000.datum397.translatedRoot
  exponent := Elkies28.K28Z000.datum395.exponent
  root0 := Elkies28.K28Z000.datum395.root
  root1 := Elkies28.K28Z000.datum396.root
  root2 := Elkies28.K28Z000.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47812, by decide⟩ ⟨47813, by decide⟩ ⟨47814, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141643) = [(47812, 2), (47813, 2), (47814, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum395 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum396 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum397 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum395 (mem239 Elkies28.K28Z000.datum395 hm0) ⟨47812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum396 (mem239 Elkies28.K28Z000.datum396 hm1) ⟨47813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum397 (mem239 Elkies28.K28Z000.datum397 hm2) ⟨47814, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141643

namespace Row141644
local instance : Fact (Nat.Prime 583651) := ⟨Elkies28.K28Z000.datum411.prime⟩
noncomputable def split : SplitData 583651 where
  t0 := Elkies28.K28Z000.datum411.translatedRoot
  t1 := Elkies28.K28Z000.datum412.translatedRoot
  t2 := Elkies28.K28Z000.datum413.translatedRoot
  exponent := Elkies28.K28Z000.datum411.exponent
  root0 := Elkies28.K28Z000.datum411.root
  root1 := Elkies28.K28Z000.datum412.root
  root2 := Elkies28.K28Z000.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47828, by decide⟩ ⟨47829, by decide⟩ ⟨47830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141644) = [(47828, 2), (47829, 2), (47830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum411 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum412 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum413 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum411 (mem239 Elkies28.K28Z000.datum411 hm0) ⟨47828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum412 (mem239 Elkies28.K28Z000.datum412 hm1) ⟨47829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum413 (mem239 Elkies28.K28Z000.datum413 hm2) ⟨47830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141644

namespace Row141645
local instance : Fact (Nat.Prime 583669) := ⟨Elkies28.K28Z000.datum415.prime⟩
noncomputable def split : SplitData 583669 where
  t0 := Elkies28.K28Z000.datum415.translatedRoot
  t1 := Elkies28.K28Z000.datum416.translatedRoot
  t2 := Elkies28.K28Z000.datum417.translatedRoot
  exponent := Elkies28.K28Z000.datum415.exponent
  root0 := Elkies28.K28Z000.datum415.root
  root1 := Elkies28.K28Z000.datum416.root
  root2 := Elkies28.K28Z000.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47832, by decide⟩ ⟨47833, by decide⟩ ⟨47834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141645) = [(47832, 2), (47833, 2), (47834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum415 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum416 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum417 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum415 (mem239 Elkies28.K28Z000.datum415 hm0) ⟨47832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum416 (mem239 Elkies28.K28Z000.datum416 hm1) ⟨47833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum417 (mem239 Elkies28.K28Z000.datum417 hm2) ⟨47834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141645

namespace Row141646
local instance : Fact (Nat.Prime 583673) := ⟨Elkies28.K28Z000.datum418.prime⟩
noncomputable def split : SplitData 583673 where
  t0 := Elkies28.K28Z000.datum418.translatedRoot
  t1 := Elkies28.K28Z000.datum419.translatedRoot
  t2 := Elkies28.K28Z000.datum420.translatedRoot
  exponent := Elkies28.K28Z000.datum418.exponent
  root0 := Elkies28.K28Z000.datum418.root
  root1 := Elkies28.K28Z000.datum419.root
  root2 := Elkies28.K28Z000.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47835, by decide⟩ ⟨47836, by decide⟩ ⟨47837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141646) = [(47835, 2), (47836, 2), (47837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum418 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum419 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum420 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum418 (mem239 Elkies28.K28Z000.datum418 hm0) ⟨47835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum419 (mem239 Elkies28.K28Z000.datum419 hm1) ⟨47836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum420 (mem239 Elkies28.K28Z000.datum420 hm2) ⟨47837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141646

namespace Row141647
local instance : Fact (Nat.Prime 583733) := ⟨Elkies28.K28Z000.datum423.prime⟩
noncomputable def split : SplitData 583733 where
  t0 := Elkies28.K28Z000.datum423.translatedRoot
  t1 := Elkies28.K28Z000.datum424.translatedRoot
  t2 := Elkies28.K28Z000.datum425.translatedRoot
  exponent := Elkies28.K28Z000.datum423.exponent
  root0 := Elkies28.K28Z000.datum423.root
  root1 := Elkies28.K28Z000.datum424.root
  root2 := Elkies28.K28Z000.datum425.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨47840, by decide⟩ ⟨47841, by decide⟩ ⟨47842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141647) = [(47840, 2), (47841, 2), (47842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum423 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum424 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum425 ∈ Elkies28.K28C239.rawData := by simp [Elkies28.K28C239.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z000.datum423 (mem239 Elkies28.K28Z000.datum423 hm0) ⟨47840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum424 (mem239 Elkies28.K28Z000.datum424 hm1) ⟨47841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z000.datum425 (mem239 Elkies28.K28Z000.datum425 hm2) ⟨47842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141647

def part000 : List (Fin 149155) := [rowFin 141548, rowFin 141549, rowFin 141550, rowFin 141551, rowFin 141552, rowFin 141553, rowFin 141554, rowFin 141555, rowFin 141556, rowFin 141557]

def part001 : List (Fin 149155) := [rowFin 141558, rowFin 141559, rowFin 141560, rowFin 141561, rowFin 141562, rowFin 141563, rowFin 141564, rowFin 141565, rowFin 141566, rowFin 141567]

def part002 : List (Fin 149155) := [rowFin 141568, rowFin 141569, rowFin 141570, rowFin 141571, rowFin 141572, rowFin 141573, rowFin 141574, rowFin 141575, rowFin 141576, rowFin 141577]

def part003 : List (Fin 149155) := [rowFin 141578, rowFin 141579, rowFin 141580, rowFin 141581, rowFin 141582, rowFin 141583, rowFin 141584, rowFin 141585, rowFin 141586, rowFin 141587]

def part004 : List (Fin 149155) := [rowFin 141588, rowFin 141589, rowFin 141590, rowFin 141591, rowFin 141592, rowFin 141593, rowFin 141594, rowFin 141595, rowFin 141596, rowFin 141597]

def part005 : List (Fin 149155) := [rowFin 141598, rowFin 141599, rowFin 141600, rowFin 141601, rowFin 141602, rowFin 141603, rowFin 141604, rowFin 141605, rowFin 141606, rowFin 141607]

def part006 : List (Fin 149155) := [rowFin 141608, rowFin 141609, rowFin 141610, rowFin 141611, rowFin 141612, rowFin 141613, rowFin 141614, rowFin 141615, rowFin 141616, rowFin 141617]

def part007 : List (Fin 149155) := [rowFin 141618, rowFin 141619, rowFin 141620, rowFin 141621, rowFin 141622, rowFin 141623, rowFin 141624, rowFin 141625, rowFin 141626, rowFin 141627]

def part008 : List (Fin 149155) := [rowFin 141628, rowFin 141629, rowFin 141630, rowFin 141631, rowFin 141632, rowFin 141633, rowFin 141634, rowFin 141635, rowFin 141636, rowFin 141637]

def part009 : List (Fin 149155) := [rowFin 141638, rowFin 141639, rowFin 141640, rowFin 141641, rowFin 141642, rowFin 141643, rowFin 141644, rowFin 141645, rowFin 141646, rowFin 141647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141548.done (And.intro Row141549.done (And.intro Row141550.done (And.intro Row141551.done (And.intro Row141552.done (And.intro Row141553.done (And.intro Row141554.done (And.intro Row141555.done (And.intro Row141556.done (Row141557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141558.done (And.intro Row141559.done (And.intro Row141560.done (And.intro Row141561.done (And.intro Row141562.done (And.intro Row141563.done (And.intro Row141564.done (And.intro Row141565.done (And.intro Row141566.done (Row141567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141568.done (And.intro Row141569.done (And.intro Row141570.done (And.intro Row141571.done (And.intro Row141572.done (And.intro Row141573.done (And.intro Row141574.done (And.intro Row141575.done (And.intro Row141576.done (Row141577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141578.done (And.intro Row141579.done (And.intro Row141580.done (And.intro Row141581.done (And.intro Row141582.done (And.intro Row141583.done (And.intro Row141584.done (And.intro Row141585.done (And.intro Row141586.done (Row141587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141588.done (And.intro Row141589.done (And.intro Row141590.done (And.intro Row141591.done (And.intro Row141592.done (And.intro Row141593.done (And.intro Row141594.done (And.intro Row141595.done (And.intro Row141596.done (Row141597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141598.done (And.intro Row141599.done (And.intro Row141600.done (And.intro Row141601.done (And.intro Row141602.done (And.intro Row141603.done (And.intro Row141604.done (And.intro Row141605.done (And.intro Row141606.done (Row141607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141608.done (And.intro Row141609.done (And.intro Row141610.done (And.intro Row141611.done (And.intro Row141612.done (And.intro Row141613.done (And.intro Row141614.done (And.intro Row141615.done (And.intro Row141616.done (Row141617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141618.done (And.intro Row141619.done (And.intro Row141620.done (And.intro Row141621.done (And.intro Row141622.done (And.intro Row141623.done (And.intro Row141624.done (And.intro Row141625.done (And.intro Row141626.done (Row141627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141628.done (And.intro Row141629.done (And.intro Row141630.done (And.intro Row141631.done (And.intro Row141632.done (And.intro Row141633.done (And.intro Row141634.done (And.intro Row141635.done (And.intro Row141636.done (Row141637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141638.done (And.intro Row141639.done (And.intro Row141640.done (And.intro Row141641.done (And.intro Row141642.done (And.intro Row141643.done (And.intro Row141644.done (And.intro Row141645.done (And.intro Row141646.done (Row141647.done)))))))))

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
end Elkies28.ScalarShards.G080
