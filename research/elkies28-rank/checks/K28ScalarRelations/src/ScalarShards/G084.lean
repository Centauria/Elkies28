import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z002

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G084
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem248 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C248.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))

private lemma mem249 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C249.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem250 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C250.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem251 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C251.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row141948
local instance : Fact (Nat.Prime 609617) := ⟨Elkies28.K28Z002.datum313.prime⟩
noncomputable def split : SplitData 609617 where
  t0 := Elkies28.K28Z002.datum313.translatedRoot
  t1 := Elkies28.K28Z002.datum314.translatedRoot
  t2 := Elkies28.K28Z002.datum315.translatedRoot
  exponent := Elkies28.K28Z002.datum313.exponent
  root0 := Elkies28.K28Z002.datum313.root
  root1 := Elkies28.K28Z002.datum314.root
  root2 := Elkies28.K28Z002.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49730, by decide⟩ ⟨49731, by decide⟩ ⟨49732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141948) = [(49730, 2), (49731, 2), (49732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum313 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum314 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum315 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum313 (mem248 Elkies28.K28Z002.datum313 hm0) ⟨49730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum314 (mem248 Elkies28.K28Z002.datum314 hm1) ⟨49731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum315 (mem248 Elkies28.K28Z002.datum315 hm2) ⟨49732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141948

namespace Row141949
local instance : Fact (Nat.Prime 609673) := ⟨Elkies28.K28Z002.datum318.prime⟩
noncomputable def split : SplitData 609673 where
  t0 := Elkies28.K28Z002.datum318.translatedRoot
  t1 := Elkies28.K28Z002.datum319.translatedRoot
  t2 := Elkies28.K28Z002.datum320.translatedRoot
  exponent := Elkies28.K28Z002.datum318.exponent
  root0 := Elkies28.K28Z002.datum318.root
  root1 := Elkies28.K28Z002.datum319.root
  root2 := Elkies28.K28Z002.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49735, by decide⟩ ⟨49736, by decide⟩ ⟨49737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141949) = [(49735, 2), (49736, 2), (49737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum318 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum319 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum320 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum318 (mem248 Elkies28.K28Z002.datum318 hm0) ⟨49735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum319 (mem248 Elkies28.K28Z002.datum319 hm1) ⟨49736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum320 (mem248 Elkies28.K28Z002.datum320 hm2) ⟨49737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141949

namespace Row141950
local instance : Fact (Nat.Prime 609683) := ⟨Elkies28.K28Z002.datum321.prime⟩
noncomputable def split : SplitData 609683 where
  t0 := Elkies28.K28Z002.datum321.translatedRoot
  t1 := Elkies28.K28Z002.datum322.translatedRoot
  t2 := Elkies28.K28Z002.datum323.translatedRoot
  exponent := Elkies28.K28Z002.datum321.exponent
  root0 := Elkies28.K28Z002.datum321.root
  root1 := Elkies28.K28Z002.datum322.root
  root2 := Elkies28.K28Z002.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49738, by decide⟩ ⟨49739, by decide⟩ ⟨49740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141950) = [(49738, 2), (49739, 2), (49740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum321 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum322 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum323 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum321 (mem248 Elkies28.K28Z002.datum321 hm0) ⟨49738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum322 (mem248 Elkies28.K28Z002.datum322 hm1) ⟨49739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum323 (mem248 Elkies28.K28Z002.datum323 hm2) ⟨49740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141950

namespace Row141951
local instance : Fact (Nat.Prime 609743) := ⟨Elkies28.K28Z002.datum325.prime⟩
noncomputable def split : SplitData 609743 where
  t0 := Elkies28.K28Z002.datum325.translatedRoot
  t1 := Elkies28.K28Z002.datum326.translatedRoot
  t2 := Elkies28.K28Z002.datum327.translatedRoot
  exponent := Elkies28.K28Z002.datum325.exponent
  root0 := Elkies28.K28Z002.datum325.root
  root1 := Elkies28.K28Z002.datum326.root
  root2 := Elkies28.K28Z002.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49742, by decide⟩ ⟨49743, by decide⟩ ⟨49744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141951) = [(49742, 2), (49743, 2), (49744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum325 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum326 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum327 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum325 (mem248 Elkies28.K28Z002.datum325 hm0) ⟨49742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum326 (mem248 Elkies28.K28Z002.datum326 hm1) ⟨49743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum327 (mem248 Elkies28.K28Z002.datum327 hm2) ⟨49744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141951

namespace Row141952
local instance : Fact (Nat.Prime 609781) := ⟨Elkies28.K28Z002.datum330.prime⟩
noncomputable def split : SplitData 609781 where
  t0 := Elkies28.K28Z002.datum330.translatedRoot
  t1 := Elkies28.K28Z002.datum331.translatedRoot
  t2 := Elkies28.K28Z002.datum332.translatedRoot
  exponent := Elkies28.K28Z002.datum330.exponent
  root0 := Elkies28.K28Z002.datum330.root
  root1 := Elkies28.K28Z002.datum331.root
  root2 := Elkies28.K28Z002.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49747, by decide⟩ ⟨49748, by decide⟩ ⟨49749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141952) = [(49747, 2), (49748, 2), (49749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum330 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum331 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum332 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum330 (mem248 Elkies28.K28Z002.datum330 hm0) ⟨49747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum331 (mem248 Elkies28.K28Z002.datum331 hm1) ⟨49748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum332 (mem248 Elkies28.K28Z002.datum332 hm2) ⟨49749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141952

namespace Row141953
local instance : Fact (Nat.Prime 609809) := ⟨Elkies28.K28Z002.datum334.prime⟩
noncomputable def split : SplitData 609809 where
  t0 := Elkies28.K28Z002.datum334.translatedRoot
  t1 := Elkies28.K28Z002.datum335.translatedRoot
  t2 := Elkies28.K28Z002.datum336.translatedRoot
  exponent := Elkies28.K28Z002.datum334.exponent
  root0 := Elkies28.K28Z002.datum334.root
  root1 := Elkies28.K28Z002.datum335.root
  root2 := Elkies28.K28Z002.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49751, by decide⟩ ⟨49752, by decide⟩ ⟨49753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141953) = [(49751, 2), (49752, 2), (49753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum334 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum335 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum336 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum334 (mem248 Elkies28.K28Z002.datum334 hm0) ⟨49751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum335 (mem248 Elkies28.K28Z002.datum335 hm1) ⟨49752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum336 (mem248 Elkies28.K28Z002.datum336 hm2) ⟨49753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141953

namespace Row141954
local instance : Fact (Nat.Prime 609913) := ⟨Elkies28.K28Z002.datum341.prime⟩
noncomputable def split : SplitData 609913 where
  t0 := Elkies28.K28Z002.datum341.translatedRoot
  t1 := Elkies28.K28Z002.datum342.translatedRoot
  t2 := Elkies28.K28Z002.datum343.translatedRoot
  exponent := Elkies28.K28Z002.datum341.exponent
  root0 := Elkies28.K28Z002.datum341.root
  root1 := Elkies28.K28Z002.datum342.root
  root2 := Elkies28.K28Z002.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49758, by decide⟩ ⟨49759, by decide⟩ ⟨49760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141954) = [(49758, 2), (49759, 2), (49760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum341 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum342 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum343 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum341 (mem248 Elkies28.K28Z002.datum341 hm0) ⟨49758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum342 (mem248 Elkies28.K28Z002.datum342 hm1) ⟨49759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum343 (mem248 Elkies28.K28Z002.datum343 hm2) ⟨49760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141954

namespace Row141955
local instance : Fact (Nat.Prime 609929) := ⟨Elkies28.K28Z002.datum345.prime⟩
noncomputable def split : SplitData 609929 where
  t0 := Elkies28.K28Z002.datum345.translatedRoot
  t1 := Elkies28.K28Z002.datum346.translatedRoot
  t2 := Elkies28.K28Z002.datum347.translatedRoot
  exponent := Elkies28.K28Z002.datum345.exponent
  root0 := Elkies28.K28Z002.datum345.root
  root1 := Elkies28.K28Z002.datum346.root
  root2 := Elkies28.K28Z002.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49762, by decide⟩ ⟨49763, by decide⟩ ⟨49764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141955) = [(49762, 2), (49763, 2), (49764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum345 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum346 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum347 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum345 (mem248 Elkies28.K28Z002.datum345 hm0) ⟨49762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum346 (mem248 Elkies28.K28Z002.datum346 hm1) ⟨49763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum347 (mem248 Elkies28.K28Z002.datum347 hm2) ⟨49764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141955

namespace Row141956
local instance : Fact (Nat.Prime 610081) := ⟨Elkies28.K28Z002.datum353.prime⟩
noncomputable def split : SplitData 610081 where
  t0 := Elkies28.K28Z002.datum353.translatedRoot
  t1 := Elkies28.K28Z002.datum354.translatedRoot
  t2 := Elkies28.K28Z002.datum355.translatedRoot
  exponent := Elkies28.K28Z002.datum353.exponent
  root0 := Elkies28.K28Z002.datum353.root
  root1 := Elkies28.K28Z002.datum354.root
  root2 := Elkies28.K28Z002.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49770, by decide⟩ ⟨49771, by decide⟩ ⟨49772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141956) = [(49770, 2), (49771, 2), (49772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum353 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum354 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum355 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum353 (mem248 Elkies28.K28Z002.datum353 hm0) ⟨49770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum354 (mem248 Elkies28.K28Z002.datum354 hm1) ⟨49771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum355 (mem248 Elkies28.K28Z002.datum355 hm2) ⟨49772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141956

namespace Row141957
local instance : Fact (Nat.Prime 610163) := ⟨Elkies28.K28Z002.datum356.prime⟩
noncomputable def split : SplitData 610163 where
  t0 := Elkies28.K28Z002.datum356.translatedRoot
  t1 := Elkies28.K28Z002.datum357.translatedRoot
  t2 := Elkies28.K28Z002.datum358.translatedRoot
  exponent := Elkies28.K28Z002.datum356.exponent
  root0 := Elkies28.K28Z002.datum356.root
  root1 := Elkies28.K28Z002.datum357.root
  root2 := Elkies28.K28Z002.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49773, by decide⟩ ⟨49774, by decide⟩ ⟨49775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141957) = [(49773, 2), (49774, 2), (49775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum356 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum357 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum358 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum356 (mem248 Elkies28.K28Z002.datum356 hm0) ⟨49773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum357 (mem248 Elkies28.K28Z002.datum357 hm1) ⟨49774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum358 (mem248 Elkies28.K28Z002.datum358 hm2) ⟨49775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141957

namespace Row141958
local instance : Fact (Nat.Prime 610219) := ⟨Elkies28.K28Z002.datum361.prime⟩
noncomputable def split : SplitData 610219 where
  t0 := Elkies28.K28Z002.datum361.translatedRoot
  t1 := Elkies28.K28Z002.datum362.translatedRoot
  t2 := Elkies28.K28Z002.datum363.translatedRoot
  exponent := Elkies28.K28Z002.datum361.exponent
  root0 := Elkies28.K28Z002.datum361.root
  root1 := Elkies28.K28Z002.datum362.root
  root2 := Elkies28.K28Z002.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49778, by decide⟩ ⟨49779, by decide⟩ ⟨49780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141958) = [(49778, 2), (49779, 2), (49780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum361 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum362 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum363 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum361 (mem248 Elkies28.K28Z002.datum361 hm0) ⟨49778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum362 (mem248 Elkies28.K28Z002.datum362 hm1) ⟨49779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum363 (mem248 Elkies28.K28Z002.datum363 hm2) ⟨49780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141958

namespace Row141959
local instance : Fact (Nat.Prime 610279) := ⟨Elkies28.K28Z002.datum365.prime⟩
noncomputable def split : SplitData 610279 where
  t0 := Elkies28.K28Z002.datum365.translatedRoot
  t1 := Elkies28.K28Z002.datum366.translatedRoot
  t2 := Elkies28.K28Z002.datum367.translatedRoot
  exponent := Elkies28.K28Z002.datum365.exponent
  root0 := Elkies28.K28Z002.datum365.root
  root1 := Elkies28.K28Z002.datum366.root
  root2 := Elkies28.K28Z002.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49782, by decide⟩ ⟨49783, by decide⟩ ⟨49784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141959) = [(49782, 2), (49783, 2), (49784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum365 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum366 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum367 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum365 (mem248 Elkies28.K28Z002.datum365 hm0) ⟨49782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum366 (mem248 Elkies28.K28Z002.datum366 hm1) ⟨49783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum367 (mem248 Elkies28.K28Z002.datum367 hm2) ⟨49784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141959

namespace Row141960
local instance : Fact (Nat.Prime 610439) := ⟨Elkies28.K28Z002.datum375.prime⟩
noncomputable def split : SplitData 610439 where
  t0 := Elkies28.K28Z002.datum375.translatedRoot
  t1 := Elkies28.K28Z002.datum376.translatedRoot
  t2 := Elkies28.K28Z002.datum377.translatedRoot
  exponent := Elkies28.K28Z002.datum375.exponent
  root0 := Elkies28.K28Z002.datum375.root
  root1 := Elkies28.K28Z002.datum376.root
  root2 := Elkies28.K28Z002.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49792, by decide⟩ ⟨49793, by decide⟩ ⟨49794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141960) = [(49792, 2), (49793, 2), (49794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum375 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum376 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum377 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum375 (mem248 Elkies28.K28Z002.datum375 hm0) ⟨49792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum376 (mem248 Elkies28.K28Z002.datum376 hm1) ⟨49793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum377 (mem248 Elkies28.K28Z002.datum377 hm2) ⟨49794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141960

namespace Row141961
local instance : Fact (Nat.Prime 610469) := ⟨Elkies28.K28Z002.datum379.prime⟩
noncomputable def split : SplitData 610469 where
  t0 := Elkies28.K28Z002.datum379.translatedRoot
  t1 := Elkies28.K28Z002.datum380.translatedRoot
  t2 := Elkies28.K28Z002.datum381.translatedRoot
  exponent := Elkies28.K28Z002.datum379.exponent
  root0 := Elkies28.K28Z002.datum379.root
  root1 := Elkies28.K28Z002.datum380.root
  root2 := Elkies28.K28Z002.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49796, by decide⟩ ⟨49797, by decide⟩ ⟨49798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141961) = [(49796, 2), (49797, 2), (49798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum379 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum380 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum381 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum379 (mem248 Elkies28.K28Z002.datum379 hm0) ⟨49796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum380 (mem248 Elkies28.K28Z002.datum380 hm1) ⟨49797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum381 (mem248 Elkies28.K28Z002.datum381 hm2) ⟨49798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141961

namespace Row141962
local instance : Fact (Nat.Prime 610583) := ⟨Elkies28.K28Z002.datum385.prime⟩
noncomputable def split : SplitData 610583 where
  t0 := Elkies28.K28Z002.datum385.translatedRoot
  t1 := Elkies28.K28Z002.datum386.translatedRoot
  t2 := Elkies28.K28Z002.datum387.translatedRoot
  exponent := Elkies28.K28Z002.datum385.exponent
  root0 := Elkies28.K28Z002.datum385.root
  root1 := Elkies28.K28Z002.datum386.root
  root2 := Elkies28.K28Z002.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49802, by decide⟩ ⟨49803, by decide⟩ ⟨49804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141962) = [(49802, 2), (49803, 2), (49804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum385 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum386 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum387 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum385 (mem249 Elkies28.K28Z002.datum385 hm0) ⟨49802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum386 (mem249 Elkies28.K28Z002.datum386 hm1) ⟨49803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum387 (mem249 Elkies28.K28Z002.datum387 hm2) ⟨49804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141962

namespace Row141963
local instance : Fact (Nat.Prime 610619) := ⟨Elkies28.K28Z002.datum388.prime⟩
noncomputable def split : SplitData 610619 where
  t0 := Elkies28.K28Z002.datum388.translatedRoot
  t1 := Elkies28.K28Z002.datum389.translatedRoot
  t2 := Elkies28.K28Z002.datum390.translatedRoot
  exponent := Elkies28.K28Z002.datum388.exponent
  root0 := Elkies28.K28Z002.datum388.root
  root1 := Elkies28.K28Z002.datum389.root
  root2 := Elkies28.K28Z002.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49805, by decide⟩ ⟨49806, by decide⟩ ⟨49807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141963) = [(49805, 2), (49806, 2), (49807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum388 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum389 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum390 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum388 (mem249 Elkies28.K28Z002.datum388 hm0) ⟨49805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum389 (mem249 Elkies28.K28Z002.datum389 hm1) ⟨49806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum390 (mem249 Elkies28.K28Z002.datum390 hm2) ⟨49807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141963

namespace Row141964
local instance : Fact (Nat.Prime 610651) := ⟨Elkies28.K28Z002.datum391.prime⟩
noncomputable def split : SplitData 610651 where
  t0 := Elkies28.K28Z002.datum391.translatedRoot
  t1 := Elkies28.K28Z002.datum392.translatedRoot
  t2 := Elkies28.K28Z002.datum393.translatedRoot
  exponent := Elkies28.K28Z002.datum391.exponent
  root0 := Elkies28.K28Z002.datum391.root
  root1 := Elkies28.K28Z002.datum392.root
  root2 := Elkies28.K28Z002.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49808, by decide⟩ ⟨49809, by decide⟩ ⟨49810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141964) = [(49808, 2), (49809, 2), (49810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum391 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum392 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum393 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum391 (mem249 Elkies28.K28Z002.datum391 hm0) ⟨49808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum392 (mem249 Elkies28.K28Z002.datum392 hm1) ⟨49809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum393 (mem249 Elkies28.K28Z002.datum393 hm2) ⟨49810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141964

namespace Row141965
local instance : Fact (Nat.Prime 610661) := ⟨Elkies28.K28Z002.datum394.prime⟩
noncomputable def split : SplitData 610661 where
  t0 := Elkies28.K28Z002.datum394.translatedRoot
  t1 := Elkies28.K28Z002.datum395.translatedRoot
  t2 := Elkies28.K28Z002.datum396.translatedRoot
  exponent := Elkies28.K28Z002.datum394.exponent
  root0 := Elkies28.K28Z002.datum394.root
  root1 := Elkies28.K28Z002.datum395.root
  root2 := Elkies28.K28Z002.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49811, by decide⟩ ⟨49812, by decide⟩ ⟨49813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141965) = [(49811, 2), (49812, 2), (49813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum394 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum395 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum396 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum394 (mem249 Elkies28.K28Z002.datum394 hm0) ⟨49811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum395 (mem249 Elkies28.K28Z002.datum395 hm1) ⟨49812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum396 (mem249 Elkies28.K28Z002.datum396 hm2) ⟨49813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141965

namespace Row141966
local instance : Fact (Nat.Prime 610787) := ⟨Elkies28.K28Z002.datum404.prime⟩
noncomputable def split : SplitData 610787 where
  t0 := Elkies28.K28Z002.datum404.translatedRoot
  t1 := Elkies28.K28Z002.datum405.translatedRoot
  t2 := Elkies28.K28Z002.datum406.translatedRoot
  exponent := Elkies28.K28Z002.datum404.exponent
  root0 := Elkies28.K28Z002.datum404.root
  root1 := Elkies28.K28Z002.datum405.root
  root2 := Elkies28.K28Z002.datum406.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49821, by decide⟩ ⟨49822, by decide⟩ ⟨49823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141966) = [(49821, 2), (49822, 2), (49823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum404 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum405 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum406 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum404 (mem249 Elkies28.K28Z002.datum404 hm0) ⟨49821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum405 (mem249 Elkies28.K28Z002.datum405 hm1) ⟨49822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum406 (mem249 Elkies28.K28Z002.datum406 hm2) ⟨49823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141966

namespace Row141967
local instance : Fact (Nat.Prime 610837) := ⟨Elkies28.K28Z002.datum409.prime⟩
noncomputable def split : SplitData 610837 where
  t0 := Elkies28.K28Z002.datum409.translatedRoot
  t1 := Elkies28.K28Z002.datum410.translatedRoot
  t2 := Elkies28.K28Z002.datum411.translatedRoot
  exponent := Elkies28.K28Z002.datum409.exponent
  root0 := Elkies28.K28Z002.datum409.root
  root1 := Elkies28.K28Z002.datum410.root
  root2 := Elkies28.K28Z002.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49826, by decide⟩ ⟨49827, by decide⟩ ⟨49828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141967) = [(49826, 2), (49827, 2), (49828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum409 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum410 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum411 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum409 (mem249 Elkies28.K28Z002.datum409 hm0) ⟨49826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum410 (mem249 Elkies28.K28Z002.datum410 hm1) ⟨49827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum411 (mem249 Elkies28.K28Z002.datum411 hm2) ⟨49828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141967

namespace Row141968
local instance : Fact (Nat.Prime 610879) := ⟨Elkies28.K28Z002.datum415.prime⟩
noncomputable def split : SplitData 610879 where
  t0 := Elkies28.K28Z002.datum415.translatedRoot
  t1 := Elkies28.K28Z002.datum416.translatedRoot
  t2 := Elkies28.K28Z002.datum417.translatedRoot
  exponent := Elkies28.K28Z002.datum415.exponent
  root0 := Elkies28.K28Z002.datum415.root
  root1 := Elkies28.K28Z002.datum416.root
  root2 := Elkies28.K28Z002.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49832, by decide⟩ ⟨49833, by decide⟩ ⟨49834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141968) = [(49832, 2), (49833, 2), (49834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum415 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum416 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum417 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum415 (mem249 Elkies28.K28Z002.datum415 hm0) ⟨49832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum416 (mem249 Elkies28.K28Z002.datum416 hm1) ⟨49833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum417 (mem249 Elkies28.K28Z002.datum417 hm2) ⟨49834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141968

namespace Row141969
local instance : Fact (Nat.Prime 611411) := ⟨Elkies28.K28Z002.datum437.prime⟩
noncomputable def split : SplitData 611411 where
  t0 := Elkies28.K28Z002.datum437.translatedRoot
  t1 := Elkies28.K28Z002.datum438.translatedRoot
  t2 := Elkies28.K28Z002.datum439.translatedRoot
  exponent := Elkies28.K28Z002.datum437.exponent
  root0 := Elkies28.K28Z002.datum437.root
  root1 := Elkies28.K28Z002.datum438.root
  root2 := Elkies28.K28Z002.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49854, by decide⟩ ⟨49855, by decide⟩ ⟨49856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141969) = [(49854, 2), (49855, 2), (49856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum437 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum438 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum439 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum437 (mem249 Elkies28.K28Z002.datum437 hm0) ⟨49854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum438 (mem249 Elkies28.K28Z002.datum438 hm1) ⟨49855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum439 (mem249 Elkies28.K28Z002.datum439 hm2) ⟨49856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141969

namespace Row141970
local instance : Fact (Nat.Prime 611453) := ⟨Elkies28.K28Z002.datum442.prime⟩
noncomputable def split : SplitData 611453 where
  t0 := Elkies28.K28Z002.datum442.translatedRoot
  t1 := Elkies28.K28Z002.datum443.translatedRoot
  t2 := Elkies28.K28Z002.datum444.translatedRoot
  exponent := Elkies28.K28Z002.datum442.exponent
  root0 := Elkies28.K28Z002.datum442.root
  root1 := Elkies28.K28Z002.datum443.root
  root2 := Elkies28.K28Z002.datum444.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49859, by decide⟩ ⟨49860, by decide⟩ ⟨49861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141970) = [(49859, 2), (49860, 2), (49861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum442 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum443 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum444 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum442 (mem249 Elkies28.K28Z002.datum442 hm0) ⟨49859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum443 (mem249 Elkies28.K28Z002.datum443 hm1) ⟨49860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum444 (mem249 Elkies28.K28Z002.datum444 hm2) ⟨49861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141970

namespace Row141971
local instance : Fact (Nat.Prime 611551) := ⟨Elkies28.K28Z002.datum450.prime⟩
noncomputable def split : SplitData 611551 where
  t0 := Elkies28.K28Z002.datum450.translatedRoot
  t1 := Elkies28.K28Z002.datum451.translatedRoot
  t2 := Elkies28.K28Z002.datum452.translatedRoot
  exponent := Elkies28.K28Z002.datum450.exponent
  root0 := Elkies28.K28Z002.datum450.root
  root1 := Elkies28.K28Z002.datum451.root
  root2 := Elkies28.K28Z002.datum452.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49867, by decide⟩ ⟨49868, by decide⟩ ⟨49869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141971) = [(49867, 2), (49868, 2), (49869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum450 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum451 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum452 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum450 (mem249 Elkies28.K28Z002.datum450 hm0) ⟨49867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum451 (mem249 Elkies28.K28Z002.datum451 hm1) ⟨49868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum452 (mem249 Elkies28.K28Z002.datum452 hm2) ⟨49869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141971

namespace Row141972
local instance : Fact (Nat.Prime 611557) := ⟨Elkies28.K28Z002.datum453.prime⟩
noncomputable def split : SplitData 611557 where
  t0 := Elkies28.K28Z002.datum453.translatedRoot
  t1 := Elkies28.K28Z002.datum454.translatedRoot
  t2 := Elkies28.K28Z002.datum455.translatedRoot
  exponent := Elkies28.K28Z002.datum453.exponent
  root0 := Elkies28.K28Z002.datum453.root
  root1 := Elkies28.K28Z002.datum454.root
  root2 := Elkies28.K28Z002.datum455.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49870, by decide⟩ ⟨49871, by decide⟩ ⟨49872, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141972) = [(49870, 2), (49871, 2), (49872, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum453 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum454 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum455 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum453 (mem249 Elkies28.K28Z002.datum453 hm0) ⟨49870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum454 (mem249 Elkies28.K28Z002.datum454 hm1) ⟨49871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum455 (mem249 Elkies28.K28Z002.datum455 hm2) ⟨49872, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141972

namespace Row141973
local instance : Fact (Nat.Prime 611729) := ⟨Elkies28.K28Z002.datum462.prime⟩
noncomputable def split : SplitData 611729 where
  t0 := Elkies28.K28Z002.datum462.translatedRoot
  t1 := Elkies28.K28Z002.datum463.translatedRoot
  t2 := Elkies28.K28Z002.datum464.translatedRoot
  exponent := Elkies28.K28Z002.datum462.exponent
  root0 := Elkies28.K28Z002.datum462.root
  root1 := Elkies28.K28Z002.datum463.root
  root2 := Elkies28.K28Z002.datum464.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49879, by decide⟩ ⟨49880, by decide⟩ ⟨49881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141973) = [(49879, 2), (49880, 2), (49881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum462 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum463 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum464 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum462 (mem249 Elkies28.K28Z002.datum462 hm0) ⟨49879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum463 (mem249 Elkies28.K28Z002.datum463 hm1) ⟨49880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum464 (mem249 Elkies28.K28Z002.datum464 hm2) ⟨49881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141973

namespace Row141974
local instance : Fact (Nat.Prime 611753) := ⟨Elkies28.K28Z002.datum465.prime⟩
noncomputable def split : SplitData 611753 where
  t0 := Elkies28.K28Z002.datum465.translatedRoot
  t1 := Elkies28.K28Z002.datum466.translatedRoot
  t2 := Elkies28.K28Z002.datum467.translatedRoot
  exponent := Elkies28.K28Z002.datum465.exponent
  root0 := Elkies28.K28Z002.datum465.root
  root1 := Elkies28.K28Z002.datum466.root
  root2 := Elkies28.K28Z002.datum467.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49882, by decide⟩ ⟨49883, by decide⟩ ⟨49884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141974) = [(49882, 2), (49883, 2), (49884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum465 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum466 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum467 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum465 (mem249 Elkies28.K28Z002.datum465 hm0) ⟨49882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum466 (mem249 Elkies28.K28Z002.datum466 hm1) ⟨49883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum467 (mem249 Elkies28.K28Z002.datum467 hm2) ⟨49884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141974

namespace Row141975
local instance : Fact (Nat.Prime 611803) := ⟨Elkies28.K28Z002.datum469.prime⟩
noncomputable def split : SplitData 611803 where
  t0 := Elkies28.K28Z002.datum469.translatedRoot
  t1 := Elkies28.K28Z002.datum470.translatedRoot
  t2 := Elkies28.K28Z002.datum471.translatedRoot
  exponent := Elkies28.K28Z002.datum469.exponent
  root0 := Elkies28.K28Z002.datum469.root
  root1 := Elkies28.K28Z002.datum470.root
  root2 := Elkies28.K28Z002.datum471.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49886, by decide⟩ ⟨49887, by decide⟩ ⟨49888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141975) = [(49886, 2), (49887, 2), (49888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum469 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum470 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum471 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum469 (mem249 Elkies28.K28Z002.datum469 hm0) ⟨49886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum470 (mem249 Elkies28.K28Z002.datum470 hm1) ⟨49887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum471 (mem249 Elkies28.K28Z002.datum471 hm2) ⟨49888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141975

namespace Row141976
local instance : Fact (Nat.Prime 611827) := ⟨Elkies28.K28Z002.datum472.prime⟩
noncomputable def split : SplitData 611827 where
  t0 := Elkies28.K28Z002.datum472.translatedRoot
  t1 := Elkies28.K28Z002.datum473.translatedRoot
  t2 := Elkies28.K28Z002.datum474.translatedRoot
  exponent := Elkies28.K28Z002.datum472.exponent
  root0 := Elkies28.K28Z002.datum472.root
  root1 := Elkies28.K28Z002.datum473.root
  root2 := Elkies28.K28Z002.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49889, by decide⟩ ⟨49890, by decide⟩ ⟨49891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141976) = [(49889, 2), (49890, 2), (49891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum472 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum473 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum474 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum472 (mem249 Elkies28.K28Z002.datum472 hm0) ⟨49889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum473 (mem249 Elkies28.K28Z002.datum473 hm1) ⟨49890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum474 (mem249 Elkies28.K28Z002.datum474 hm2) ⟨49891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141976

namespace Row141977
local instance : Fact (Nat.Prime 611887) := ⟨Elkies28.K28Z002.datum477.prime⟩
noncomputable def split : SplitData 611887 where
  t0 := Elkies28.K28Z002.datum477.translatedRoot
  t1 := Elkies28.K28Z002.datum478.translatedRoot
  t2 := Elkies28.K28Z002.datum479.translatedRoot
  exponent := Elkies28.K28Z002.datum477.exponent
  root0 := Elkies28.K28Z002.datum477.root
  root1 := Elkies28.K28Z002.datum478.root
  root2 := Elkies28.K28Z002.datum479.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49894, by decide⟩ ⟨49895, by decide⟩ ⟨49896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141977) = [(49894, 2), (49895, 2), (49896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum477 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum478 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum479 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum477 (mem249 Elkies28.K28Z002.datum477 hm0) ⟨49894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum478 (mem249 Elkies28.K28Z002.datum478 hm1) ⟨49895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum479 (mem249 Elkies28.K28Z002.datum479 hm2) ⟨49896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141977

namespace Row141978
local instance : Fact (Nat.Prime 611957) := ⟨Elkies28.K28Z002.datum483.prime⟩
noncomputable def split : SplitData 611957 where
  t0 := Elkies28.K28Z002.datum483.translatedRoot
  t1 := Elkies28.K28Z002.datum484.translatedRoot
  t2 := Elkies28.K28Z002.datum485.translatedRoot
  exponent := Elkies28.K28Z002.datum483.exponent
  root0 := Elkies28.K28Z002.datum483.root
  root1 := Elkies28.K28Z002.datum484.root
  root2 := Elkies28.K28Z002.datum485.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49900, by decide⟩ ⟨49901, by decide⟩ ⟨49902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141978) = [(49900, 2), (49901, 2), (49902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum483 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum484 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum485 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum483 (mem249 Elkies28.K28Z002.datum483 hm0) ⟨49900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum484 (mem249 Elkies28.K28Z002.datum484 hm1) ⟨49901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum485 (mem249 Elkies28.K28Z002.datum485 hm2) ⟨49902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141978

namespace Row141979
local instance : Fact (Nat.Prime 612023) := ⟨Elkies28.K28Z002.datum490.prime⟩
noncomputable def split : SplitData 612023 where
  t0 := Elkies28.K28Z002.datum490.translatedRoot
  t1 := Elkies28.K28Z002.datum491.translatedRoot
  t2 := Elkies28.K28Z002.datum492.translatedRoot
  exponent := Elkies28.K28Z002.datum490.exponent
  root0 := Elkies28.K28Z002.datum490.root
  root1 := Elkies28.K28Z002.datum491.root
  root2 := Elkies28.K28Z002.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49907, by decide⟩ ⟨49908, by decide⟩ ⟨49909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141979) = [(49907, 2), (49908, 2), (49909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum490 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum491 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum492 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum490 (mem249 Elkies28.K28Z002.datum490 hm0) ⟨49907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum491 (mem249 Elkies28.K28Z002.datum491 hm1) ⟨49908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum492 (mem249 Elkies28.K28Z002.datum492 hm2) ⟨49909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141979

namespace Row141980
local instance : Fact (Nat.Prime 612037) := ⟨Elkies28.K28Z002.datum493.prime⟩
noncomputable def split : SplitData 612037 where
  t0 := Elkies28.K28Z002.datum493.translatedRoot
  t1 := Elkies28.K28Z002.datum494.translatedRoot
  t2 := Elkies28.K28Z002.datum495.translatedRoot
  exponent := Elkies28.K28Z002.datum493.exponent
  root0 := Elkies28.K28Z002.datum493.root
  root1 := Elkies28.K28Z002.datum494.root
  root2 := Elkies28.K28Z002.datum495.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49910, by decide⟩ ⟨49911, by decide⟩ ⟨49912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141980) = [(49910, 2), (49911, 2), (49912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum493 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum494 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum495 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum493 (mem249 Elkies28.K28Z002.datum493 hm0) ⟨49910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum494 (mem249 Elkies28.K28Z002.datum494 hm1) ⟨49911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum495 (mem249 Elkies28.K28Z002.datum495 hm2) ⟨49912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141980

namespace Row141981
local instance : Fact (Nat.Prime 612113) := ⟨Elkies28.K28Z002.datum501.prime⟩
noncomputable def split : SplitData 612113 where
  t0 := Elkies28.K28Z002.datum501.translatedRoot
  t1 := Elkies28.K28Z002.datum502.translatedRoot
  t2 := Elkies28.K28Z002.datum503.translatedRoot
  exponent := Elkies28.K28Z002.datum501.exponent
  root0 := Elkies28.K28Z002.datum501.root
  root1 := Elkies28.K28Z002.datum502.root
  root2 := Elkies28.K28Z002.datum503.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49918, by decide⟩ ⟨49919, by decide⟩ ⟨49920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141981) = [(49918, 2), (49919, 2), (49920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum501 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum502 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum503 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum501 (mem249 Elkies28.K28Z002.datum501 hm0) ⟨49918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum502 (mem249 Elkies28.K28Z002.datum502 hm1) ⟨49919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum503 (mem249 Elkies28.K28Z002.datum503 hm2) ⟨49920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141981

namespace Row141982
local instance : Fact (Nat.Prime 612137) := ⟨Elkies28.K28Z002.datum505.prime⟩
noncomputable def split : SplitData 612137 where
  t0 := Elkies28.K28Z002.datum505.translatedRoot
  t1 := Elkies28.K28Z002.datum506.translatedRoot
  t2 := Elkies28.K28Z002.datum507.translatedRoot
  exponent := Elkies28.K28Z002.datum505.exponent
  root0 := Elkies28.K28Z002.datum505.root
  root1 := Elkies28.K28Z002.datum506.root
  root2 := Elkies28.K28Z002.datum507.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49922, by decide⟩ ⟨49923, by decide⟩ ⟨49924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141982) = [(49922, 2), (49923, 2), (49924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum505 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum506 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum507 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum505 (mem249 Elkies28.K28Z002.datum505 hm0) ⟨49922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum506 (mem249 Elkies28.K28Z002.datum506 hm1) ⟨49923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum507 (mem249 Elkies28.K28Z002.datum507 hm2) ⟨49924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141982

namespace Row141983
local instance : Fact (Nat.Prime 612217) := ⟨Elkies28.K28Z002.datum510.prime⟩
noncomputable def split : SplitData 612217 where
  t0 := Elkies28.K28Z002.datum510.translatedRoot
  t1 := Elkies28.K28Z002.datum511.translatedRoot
  t2 := Elkies28.K28Z002.datum512.translatedRoot
  exponent := Elkies28.K28Z002.datum510.exponent
  root0 := Elkies28.K28Z002.datum510.root
  root1 := Elkies28.K28Z002.datum511.root
  root2 := Elkies28.K28Z002.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49927, by decide⟩ ⟨49928, by decide⟩ ⟨49929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141983) = [(49927, 2), (49928, 2), (49929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum510 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum511 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum512 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum510 (mem249 Elkies28.K28Z002.datum510 hm0) ⟨49927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum511 (mem249 Elkies28.K28Z002.datum511 hm1) ⟨49928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum512 (mem249 Elkies28.K28Z002.datum512 hm2) ⟨49929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141983

namespace Row141984
local instance : Fact (Nat.Prime 612317) := ⟨Elkies28.K28Z002.datum517.prime⟩
noncomputable def split : SplitData 612317 where
  t0 := Elkies28.K28Z002.datum517.translatedRoot
  t1 := Elkies28.K28Z002.datum518.translatedRoot
  t2 := Elkies28.K28Z002.datum519.translatedRoot
  exponent := Elkies28.K28Z002.datum517.exponent
  root0 := Elkies28.K28Z002.datum517.root
  root1 := Elkies28.K28Z002.datum518.root
  root2 := Elkies28.K28Z002.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49934, by decide⟩ ⟨49935, by decide⟩ ⟨49936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141984) = [(49934, 2), (49935, 2), (49936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum517 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum518 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum519 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum517 (mem249 Elkies28.K28Z002.datum517 hm0) ⟨49934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum518 (mem249 Elkies28.K28Z002.datum518 hm1) ⟨49935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum519 (mem249 Elkies28.K28Z002.datum519 hm2) ⟨49936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141984

namespace Row141985
local instance : Fact (Nat.Prime 612377) := ⟨Elkies28.K28Z002.datum523.prime⟩
noncomputable def split : SplitData 612377 where
  t0 := Elkies28.K28Z002.datum523.translatedRoot
  t1 := Elkies28.K28Z002.datum524.translatedRoot
  t2 := Elkies28.K28Z002.datum525.translatedRoot
  exponent := Elkies28.K28Z002.datum523.exponent
  root0 := Elkies28.K28Z002.datum523.root
  root1 := Elkies28.K28Z002.datum524.root
  root2 := Elkies28.K28Z002.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49940, by decide⟩ ⟨49941, by decide⟩ ⟨49942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141985) = [(49940, 2), (49941, 2), (49942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum523 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum524 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum525 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum523 (mem249 Elkies28.K28Z002.datum523 hm0) ⟨49940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum524 (mem249 Elkies28.K28Z002.datum524 hm1) ⟨49941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum525 (mem249 Elkies28.K28Z002.datum525 hm2) ⟨49942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141985

namespace Row141986
local instance : Fact (Nat.Prime 612407) := ⟨Elkies28.K28Z002.datum528.prime⟩
noncomputable def split : SplitData 612407 where
  t0 := Elkies28.K28Z002.datum528.translatedRoot
  t1 := Elkies28.K28Z002.datum529.translatedRoot
  t2 := Elkies28.K28Z002.datum530.translatedRoot
  exponent := Elkies28.K28Z002.datum528.exponent
  root0 := Elkies28.K28Z002.datum528.root
  root1 := Elkies28.K28Z002.datum529.root
  root2 := Elkies28.K28Z002.datum530.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49945, by decide⟩ ⟨49946, by decide⟩ ⟨49947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141986) = [(49945, 2), (49946, 2), (49947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum528 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum529 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum530 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum528 (mem249 Elkies28.K28Z002.datum528 hm0) ⟨49945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum529 (mem249 Elkies28.K28Z002.datum529 hm1) ⟨49946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum530 (mem249 Elkies28.K28Z002.datum530 hm2) ⟨49947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141986

namespace Row141987
local instance : Fact (Nat.Prime 612553) := ⟨Elkies28.K28Z002.datum533.prime⟩
noncomputable def split : SplitData 612553 where
  t0 := Elkies28.K28Z002.datum533.translatedRoot
  t1 := Elkies28.K28Z002.datum534.translatedRoot
  t2 := Elkies28.K28Z002.datum535.translatedRoot
  exponent := Elkies28.K28Z002.datum533.exponent
  root0 := Elkies28.K28Z002.datum533.root
  root1 := Elkies28.K28Z002.datum534.root
  root2 := Elkies28.K28Z002.datum535.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49950, by decide⟩ ⟨49951, by decide⟩ ⟨49952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141987) = [(49950, 2), (49951, 2), (49952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum533 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum534 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum535 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum533 (mem249 Elkies28.K28Z002.datum533 hm0) ⟨49950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum534 (mem249 Elkies28.K28Z002.datum534 hm1) ⟨49951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum535 (mem249 Elkies28.K28Z002.datum535 hm2) ⟨49952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141987

namespace Row141988
local instance : Fact (Nat.Prime 612637) := ⟨Elkies28.K28Z002.datum537.prime⟩
noncomputable def split : SplitData 612637 where
  t0 := Elkies28.K28Z002.datum537.translatedRoot
  t1 := Elkies28.K28Z002.datum538.translatedRoot
  t2 := Elkies28.K28Z002.datum539.translatedRoot
  exponent := Elkies28.K28Z002.datum537.exponent
  root0 := Elkies28.K28Z002.datum537.root
  root1 := Elkies28.K28Z002.datum538.root
  root2 := Elkies28.K28Z002.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49954, by decide⟩ ⟨49955, by decide⟩ ⟨49956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141988) = [(49954, 2), (49955, 2), (49956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum537 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum538 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum539 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum537 (mem249 Elkies28.K28Z002.datum537 hm0) ⟨49954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum538 (mem249 Elkies28.K28Z002.datum538 hm1) ⟨49955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum539 (mem249 Elkies28.K28Z002.datum539 hm2) ⟨49956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141988

namespace Row141989
local instance : Fact (Nat.Prime 612649) := ⟨Elkies28.K28Z002.datum541.prime⟩
noncomputable def split : SplitData 612649 where
  t0 := Elkies28.K28Z002.datum541.translatedRoot
  t1 := Elkies28.K28Z002.datum542.translatedRoot
  t2 := Elkies28.K28Z002.datum543.translatedRoot
  exponent := Elkies28.K28Z002.datum541.exponent
  root0 := Elkies28.K28Z002.datum541.root
  root1 := Elkies28.K28Z002.datum542.root
  root2 := Elkies28.K28Z002.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49958, by decide⟩ ⟨49959, by decide⟩ ⟨49960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141989) = [(49958, 2), (49959, 2), (49960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum541 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum542 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum543 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum541 (mem249 Elkies28.K28Z002.datum541 hm0) ⟨49958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum542 (mem249 Elkies28.K28Z002.datum542 hm1) ⟨49959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum543 (mem249 Elkies28.K28Z002.datum543 hm2) ⟨49960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141989

namespace Row141990
local instance : Fact (Nat.Prime 612679) := ⟨Elkies28.K28Z002.datum545.prime⟩
noncomputable def split : SplitData 612679 where
  t0 := Elkies28.K28Z002.datum545.translatedRoot
  t1 := Elkies28.K28Z002.datum546.translatedRoot
  t2 := Elkies28.K28Z002.datum547.translatedRoot
  exponent := Elkies28.K28Z002.datum545.exponent
  root0 := Elkies28.K28Z002.datum545.root
  root1 := Elkies28.K28Z002.datum546.root
  root2 := Elkies28.K28Z002.datum547.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49962, by decide⟩ ⟨49963, by decide⟩ ⟨49964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141990) = [(49962, 2), (49963, 2), (49964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum545 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum546 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum547 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum545 (mem249 Elkies28.K28Z002.datum545 hm0) ⟨49962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum546 (mem249 Elkies28.K28Z002.datum546 hm1) ⟨49963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum547 (mem249 Elkies28.K28Z002.datum547 hm2) ⟨49964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141990

namespace Row141991
local instance : Fact (Nat.Prime 612719) := ⟨Elkies28.K28Z002.datum548.prime⟩
noncomputable def split : SplitData 612719 where
  t0 := Elkies28.K28Z002.datum548.translatedRoot
  t1 := Elkies28.K28Z002.datum549.translatedRoot
  t2 := Elkies28.K28Z002.datum550.translatedRoot
  exponent := Elkies28.K28Z002.datum548.exponent
  root0 := Elkies28.K28Z002.datum548.root
  root1 := Elkies28.K28Z002.datum549.root
  root2 := Elkies28.K28Z002.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49965, by decide⟩ ⟨49966, by decide⟩ ⟨49967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141991) = [(49965, 2), (49966, 2), (49967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum548 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum549 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum550 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum548 (mem249 Elkies28.K28Z002.datum548 hm0) ⟨49965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum549 (mem249 Elkies28.K28Z002.datum549 hm1) ⟨49966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum550 (mem249 Elkies28.K28Z002.datum550 hm2) ⟨49967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141991

namespace Row141992
local instance : Fact (Nat.Prime 612847) := ⟨Elkies28.K28Z002.datum558.prime⟩
noncomputable def split : SplitData 612847 where
  t0 := Elkies28.K28Z002.datum558.translatedRoot
  t1 := Elkies28.K28Z002.datum559.translatedRoot
  t2 := Elkies28.K28Z002.datum560.translatedRoot
  exponent := Elkies28.K28Z002.datum558.exponent
  root0 := Elkies28.K28Z002.datum558.root
  root1 := Elkies28.K28Z002.datum559.root
  root2 := Elkies28.K28Z002.datum560.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49975, by decide⟩ ⟨49976, by decide⟩ ⟨49977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141992) = [(49975, 2), (49976, 2), (49977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum558 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum559 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum560 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum558 (mem249 Elkies28.K28Z002.datum558 hm0) ⟨49975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum559 (mem249 Elkies28.K28Z002.datum559 hm1) ⟨49976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum560 (mem249 Elkies28.K28Z002.datum560 hm2) ⟨49977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141992

namespace Row141993
local instance : Fact (Nat.Prime 612889) := ⟨Elkies28.K28Z002.datum562.prime⟩
noncomputable def split : SplitData 612889 where
  t0 := Elkies28.K28Z002.datum562.translatedRoot
  t1 := Elkies28.K28Z002.datum563.translatedRoot
  t2 := Elkies28.K28Z002.datum564.translatedRoot
  exponent := Elkies28.K28Z002.datum562.exponent
  root0 := Elkies28.K28Z002.datum562.root
  root1 := Elkies28.K28Z002.datum563.root
  root2 := Elkies28.K28Z002.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49979, by decide⟩ ⟨49980, by decide⟩ ⟨49981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141993) = [(49979, 2), (49980, 2), (49981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum562 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum563 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum564 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum562 (mem249 Elkies28.K28Z002.datum562 hm0) ⟨49979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum563 (mem249 Elkies28.K28Z002.datum563 hm1) ⟨49980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum564 (mem249 Elkies28.K28Z002.datum564 hm2) ⟨49981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141993

namespace Row141994
local instance : Fact (Nat.Prime 612947) := ⟨Elkies28.K28Z002.datum567.prime⟩
noncomputable def split : SplitData 612947 where
  t0 := Elkies28.K28Z002.datum567.translatedRoot
  t1 := Elkies28.K28Z002.datum568.translatedRoot
  t2 := Elkies28.K28Z002.datum569.translatedRoot
  exponent := Elkies28.K28Z002.datum567.exponent
  root0 := Elkies28.K28Z002.datum567.root
  root1 := Elkies28.K28Z002.datum568.root
  root2 := Elkies28.K28Z002.datum569.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49984, by decide⟩ ⟨49985, by decide⟩ ⟨49986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141994) = [(49984, 2), (49985, 2), (49986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum567 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum568 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum569 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum567 (mem249 Elkies28.K28Z002.datum567 hm0) ⟨49984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum568 (mem249 Elkies28.K28Z002.datum568 hm1) ⟨49985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum569 (mem249 Elkies28.K28Z002.datum569 hm2) ⟨49986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141994

namespace Row141995
local instance : Fact (Nat.Prime 613153) := ⟨Elkies28.K28Z002.datum577.prime⟩
noncomputable def split : SplitData 613153 where
  t0 := Elkies28.K28Z002.datum577.translatedRoot
  t1 := Elkies28.K28Z002.datum578.translatedRoot
  t2 := Elkies28.K28Z002.datum579.translatedRoot
  exponent := Elkies28.K28Z002.datum577.exponent
  root0 := Elkies28.K28Z002.datum577.root
  root1 := Elkies28.K28Z002.datum578.root
  root2 := Elkies28.K28Z002.datum579.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49994, by decide⟩ ⟨49995, by decide⟩ ⟨49996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141995) = [(49994, 2), (49995, 2), (49996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum577 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum578 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum579 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum577 (mem249 Elkies28.K28Z002.datum577 hm0) ⟨49994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum578 (mem249 Elkies28.K28Z002.datum578 hm1) ⟨49995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum579 (mem249 Elkies28.K28Z002.datum579 hm2) ⟨49996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141995

namespace Row141996
local instance : Fact (Nat.Prime 613163) := ⟨Elkies28.K28Z002.datum580.prime⟩
noncomputable def split : SplitData 613163 where
  t0 := Elkies28.K28Z002.datum580.translatedRoot
  t1 := Elkies28.K28Z002.datum581.translatedRoot
  t2 := Elkies28.K28Z002.datum582.translatedRoot
  exponent := Elkies28.K28Z002.datum580.exponent
  root0 := Elkies28.K28Z002.datum580.root
  root1 := Elkies28.K28Z002.datum581.root
  root2 := Elkies28.K28Z002.datum582.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49997, by decide⟩ ⟨49998, by decide⟩ ⟨49999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141996) = [(49997, 2), (49998, 2), (49999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum580 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum581 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum582 ∈ Elkies28.K28C249.rawData := by simp [Elkies28.K28C249.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum580 (mem249 Elkies28.K28Z002.datum580 hm0) ⟨49997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum581 (mem249 Elkies28.K28Z002.datum581 hm1) ⟨49998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum582 (mem249 Elkies28.K28Z002.datum582 hm2) ⟨49999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141996

namespace Row141997
local instance : Fact (Nat.Prime 613231) := ⟨Elkies28.K28Z002.datum591.prime⟩
noncomputable def split : SplitData 613231 where
  t0 := Elkies28.K28Z002.datum591.translatedRoot
  t1 := Elkies28.K28Z002.datum592.translatedRoot
  t2 := Elkies28.K28Z002.datum593.translatedRoot
  exponent := Elkies28.K28Z002.datum591.exponent
  root0 := Elkies28.K28Z002.datum591.root
  root1 := Elkies28.K28Z002.datum592.root
  root2 := Elkies28.K28Z002.datum593.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50008, by decide⟩ ⟨50009, by decide⟩ ⟨50010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141997) = [(50008, 2), (50009, 2), (50010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum591 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum592 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum593 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum591 (mem250 Elkies28.K28Z002.datum591 hm0) ⟨50008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum592 (mem250 Elkies28.K28Z002.datum592 hm1) ⟨50009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum593 (mem250 Elkies28.K28Z002.datum593 hm2) ⟨50010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141997

namespace Row141998
local instance : Fact (Nat.Prime 613289) := ⟨Elkies28.K28Z002.datum596.prime⟩
noncomputable def split : SplitData 613289 where
  t0 := Elkies28.K28Z002.datum596.translatedRoot
  t1 := Elkies28.K28Z002.datum597.translatedRoot
  t2 := Elkies28.K28Z002.datum598.translatedRoot
  exponent := Elkies28.K28Z002.datum596.exponent
  root0 := Elkies28.K28Z002.datum596.root
  root1 := Elkies28.K28Z002.datum597.root
  root2 := Elkies28.K28Z002.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50013, by decide⟩ ⟨50014, by decide⟩ ⟨50015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141998) = [(50013, 2), (50014, 2), (50015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum596 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum597 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum598 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum596 (mem250 Elkies28.K28Z002.datum596 hm0) ⟨50013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum597 (mem250 Elkies28.K28Z002.datum597 hm1) ⟨50014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum598 (mem250 Elkies28.K28Z002.datum598 hm2) ⟨50015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141998

namespace Row141999
local instance : Fact (Nat.Prime 613357) := ⟨Elkies28.K28Z002.datum601.prime⟩
noncomputable def split : SplitData 613357 where
  t0 := Elkies28.K28Z002.datum601.translatedRoot
  t1 := Elkies28.K28Z002.datum602.translatedRoot
  t2 := Elkies28.K28Z002.datum603.translatedRoot
  exponent := Elkies28.K28Z002.datum601.exponent
  root0 := Elkies28.K28Z002.datum601.root
  root1 := Elkies28.K28Z002.datum602.root
  root2 := Elkies28.K28Z002.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50018, by decide⟩ ⟨50019, by decide⟩ ⟨50020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141999) = [(50018, 2), (50019, 2), (50020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum601 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum602 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum603 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum601 (mem250 Elkies28.K28Z002.datum601 hm0) ⟨50018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum602 (mem250 Elkies28.K28Z002.datum602 hm1) ⟨50019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum603 (mem250 Elkies28.K28Z002.datum603 hm2) ⟨50020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141999

namespace Row142000
local instance : Fact (Nat.Prime 613363) := ⟨Elkies28.K28Z002.datum604.prime⟩
noncomputable def split : SplitData 613363 where
  t0 := Elkies28.K28Z002.datum604.translatedRoot
  t1 := Elkies28.K28Z002.datum605.translatedRoot
  t2 := Elkies28.K28Z002.datum606.translatedRoot
  exponent := Elkies28.K28Z002.datum604.exponent
  root0 := Elkies28.K28Z002.datum604.root
  root1 := Elkies28.K28Z002.datum605.root
  root2 := Elkies28.K28Z002.datum606.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50021, by decide⟩ ⟨50022, by decide⟩ ⟨50023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142000) = [(50021, 2), (50022, 2), (50023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum604 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum605 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum606 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum604 (mem250 Elkies28.K28Z002.datum604 hm0) ⟨50021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum605 (mem250 Elkies28.K28Z002.datum605 hm1) ⟨50022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum606 (mem250 Elkies28.K28Z002.datum606 hm2) ⟨50023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142000

namespace Row142001
local instance : Fact (Nat.Prime 613381) := ⟨Elkies28.K28Z002.datum608.prime⟩
noncomputable def split : SplitData 613381 where
  t0 := Elkies28.K28Z002.datum608.translatedRoot
  t1 := Elkies28.K28Z002.datum609.translatedRoot
  t2 := Elkies28.K28Z002.datum610.translatedRoot
  exponent := Elkies28.K28Z002.datum608.exponent
  root0 := Elkies28.K28Z002.datum608.root
  root1 := Elkies28.K28Z002.datum609.root
  root2 := Elkies28.K28Z002.datum610.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50025, by decide⟩ ⟨50026, by decide⟩ ⟨50027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142001) = [(50025, 2), (50026, 2), (50027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum608 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum609 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum610 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum608 (mem250 Elkies28.K28Z002.datum608 hm0) ⟨50025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum609 (mem250 Elkies28.K28Z002.datum609 hm1) ⟨50026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum610 (mem250 Elkies28.K28Z002.datum610 hm2) ⟨50027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142001

namespace Row142002
local instance : Fact (Nat.Prime 613549) := ⟨Elkies28.K28Z002.datum617.prime⟩
noncomputable def split : SplitData 613549 where
  t0 := Elkies28.K28Z002.datum617.translatedRoot
  t1 := Elkies28.K28Z002.datum618.translatedRoot
  t2 := Elkies28.K28Z002.datum619.translatedRoot
  exponent := Elkies28.K28Z002.datum617.exponent
  root0 := Elkies28.K28Z002.datum617.root
  root1 := Elkies28.K28Z002.datum618.root
  root2 := Elkies28.K28Z002.datum619.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50034, by decide⟩ ⟨50035, by decide⟩ ⟨50036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142002) = [(50034, 2), (50035, 2), (50036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum617 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum618 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum619 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum617 (mem250 Elkies28.K28Z002.datum617 hm0) ⟨50034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum618 (mem250 Elkies28.K28Z002.datum618 hm1) ⟨50035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum619 (mem250 Elkies28.K28Z002.datum619 hm2) ⟨50036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142002

namespace Row142003
local instance : Fact (Nat.Prime 613759) := ⟨Elkies28.K28Z002.datum623.prime⟩
noncomputable def split : SplitData 613759 where
  t0 := Elkies28.K28Z002.datum623.translatedRoot
  t1 := Elkies28.K28Z002.datum624.translatedRoot
  t2 := Elkies28.K28Z002.datum625.translatedRoot
  exponent := Elkies28.K28Z002.datum623.exponent
  root0 := Elkies28.K28Z002.datum623.root
  root1 := Elkies28.K28Z002.datum624.root
  root2 := Elkies28.K28Z002.datum625.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50040, by decide⟩ ⟨50041, by decide⟩ ⟨50042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142003) = [(50040, 2), (50041, 2), (50042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum623 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum624 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum625 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum623 (mem250 Elkies28.K28Z002.datum623 hm0) ⟨50040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum624 (mem250 Elkies28.K28Z002.datum624 hm1) ⟨50041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum625 (mem250 Elkies28.K28Z002.datum625 hm2) ⟨50042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142003

namespace Row142004
local instance : Fact (Nat.Prime 613763) := ⟨Elkies28.K28Z002.datum626.prime⟩
noncomputable def split : SplitData 613763 where
  t0 := Elkies28.K28Z002.datum626.translatedRoot
  t1 := Elkies28.K28Z002.datum627.translatedRoot
  t2 := Elkies28.K28Z002.datum628.translatedRoot
  exponent := Elkies28.K28Z002.datum626.exponent
  root0 := Elkies28.K28Z002.datum626.root
  root1 := Elkies28.K28Z002.datum627.root
  root2 := Elkies28.K28Z002.datum628.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50043, by decide⟩ ⟨50044, by decide⟩ ⟨50045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142004) = [(50043, 2), (50044, 2), (50045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum626 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum627 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum628 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum626 (mem250 Elkies28.K28Z002.datum626 hm0) ⟨50043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum627 (mem250 Elkies28.K28Z002.datum627 hm1) ⟨50044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum628 (mem250 Elkies28.K28Z002.datum628 hm2) ⟨50045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142004

namespace Row142005
local instance : Fact (Nat.Prime 613813) := ⟨Elkies28.K28Z002.datum630.prime⟩
noncomputable def split : SplitData 613813 where
  t0 := Elkies28.K28Z002.datum630.translatedRoot
  t1 := Elkies28.K28Z002.datum631.translatedRoot
  t2 := Elkies28.K28Z002.datum632.translatedRoot
  exponent := Elkies28.K28Z002.datum630.exponent
  root0 := Elkies28.K28Z002.datum630.root
  root1 := Elkies28.K28Z002.datum631.root
  root2 := Elkies28.K28Z002.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50047, by decide⟩ ⟨50048, by decide⟩ ⟨50049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142005) = [(50047, 2), (50048, 2), (50049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum630 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum631 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum632 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum630 (mem250 Elkies28.K28Z002.datum630 hm0) ⟨50047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum631 (mem250 Elkies28.K28Z002.datum631 hm1) ⟨50048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum632 (mem250 Elkies28.K28Z002.datum632 hm2) ⟨50049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142005

namespace Row142006
local instance : Fact (Nat.Prime 613849) := ⟨Elkies28.K28Z002.datum635.prime⟩
noncomputable def split : SplitData 613849 where
  t0 := Elkies28.K28Z002.datum635.translatedRoot
  t1 := Elkies28.K28Z002.datum636.translatedRoot
  t2 := Elkies28.K28Z002.datum637.translatedRoot
  exponent := Elkies28.K28Z002.datum635.exponent
  root0 := Elkies28.K28Z002.datum635.root
  root1 := Elkies28.K28Z002.datum636.root
  root2 := Elkies28.K28Z002.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50052, by decide⟩ ⟨50053, by decide⟩ ⟨50054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142006) = [(50052, 2), (50053, 2), (50054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum635 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum636 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum637 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum635 (mem250 Elkies28.K28Z002.datum635 hm0) ⟨50052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum636 (mem250 Elkies28.K28Z002.datum636 hm1) ⟨50053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum637 (mem250 Elkies28.K28Z002.datum637 hm2) ⟨50054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142006

namespace Row142007
local instance : Fact (Nat.Prime 614093) := ⟨Elkies28.K28Z002.datum646.prime⟩
noncomputable def split : SplitData 614093 where
  t0 := Elkies28.K28Z002.datum646.translatedRoot
  t1 := Elkies28.K28Z002.datum647.translatedRoot
  t2 := Elkies28.K28Z002.datum648.translatedRoot
  exponent := Elkies28.K28Z002.datum646.exponent
  root0 := Elkies28.K28Z002.datum646.root
  root1 := Elkies28.K28Z002.datum647.root
  root2 := Elkies28.K28Z002.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50063, by decide⟩ ⟨50064, by decide⟩ ⟨50065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142007) = [(50063, 2), (50064, 2), (50065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum646 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum647 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum648 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum646 (mem250 Elkies28.K28Z002.datum646 hm0) ⟨50063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum647 (mem250 Elkies28.K28Z002.datum647 hm1) ⟨50064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum648 (mem250 Elkies28.K28Z002.datum648 hm2) ⟨50065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142007

namespace Row142008
local instance : Fact (Nat.Prime 614129) := ⟨Elkies28.K28Z002.datum650.prime⟩
noncomputable def split : SplitData 614129 where
  t0 := Elkies28.K28Z002.datum650.translatedRoot
  t1 := Elkies28.K28Z002.datum651.translatedRoot
  t2 := Elkies28.K28Z002.datum652.translatedRoot
  exponent := Elkies28.K28Z002.datum650.exponent
  root0 := Elkies28.K28Z002.datum650.root
  root1 := Elkies28.K28Z002.datum651.root
  root2 := Elkies28.K28Z002.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50067, by decide⟩ ⟨50068, by decide⟩ ⟨50069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142008) = [(50067, 2), (50068, 2), (50069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum650 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum651 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum652 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum650 (mem250 Elkies28.K28Z002.datum650 hm0) ⟨50067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum651 (mem250 Elkies28.K28Z002.datum651 hm1) ⟨50068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum652 (mem250 Elkies28.K28Z002.datum652 hm2) ⟨50069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142008

namespace Row142009
local instance : Fact (Nat.Prime 614167) := ⟨Elkies28.K28Z002.datum655.prime⟩
noncomputable def split : SplitData 614167 where
  t0 := Elkies28.K28Z002.datum655.translatedRoot
  t1 := Elkies28.K28Z002.datum656.translatedRoot
  t2 := Elkies28.K28Z002.datum657.translatedRoot
  exponent := Elkies28.K28Z002.datum655.exponent
  root0 := Elkies28.K28Z002.datum655.root
  root1 := Elkies28.K28Z002.datum656.root
  root2 := Elkies28.K28Z002.datum657.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50072, by decide⟩ ⟨50073, by decide⟩ ⟨50074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142009) = [(50072, 2), (50073, 2), (50074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum655 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum656 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum657 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum655 (mem250 Elkies28.K28Z002.datum655 hm0) ⟨50072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum656 (mem250 Elkies28.K28Z002.datum656 hm1) ⟨50073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum657 (mem250 Elkies28.K28Z002.datum657 hm2) ⟨50074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142009

namespace Row142010
local instance : Fact (Nat.Prime 614177) := ⟨Elkies28.K28Z002.datum658.prime⟩
noncomputable def split : SplitData 614177 where
  t0 := Elkies28.K28Z002.datum658.translatedRoot
  t1 := Elkies28.K28Z002.datum659.translatedRoot
  t2 := Elkies28.K28Z002.datum660.translatedRoot
  exponent := Elkies28.K28Z002.datum658.exponent
  root0 := Elkies28.K28Z002.datum658.root
  root1 := Elkies28.K28Z002.datum659.root
  root2 := Elkies28.K28Z002.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50075, by decide⟩ ⟨50076, by decide⟩ ⟨50077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142010) = [(50075, 2), (50076, 2), (50077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum658 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum659 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum660 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum658 (mem250 Elkies28.K28Z002.datum658 hm0) ⟨50075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum659 (mem250 Elkies28.K28Z002.datum659 hm1) ⟨50076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum660 (mem250 Elkies28.K28Z002.datum660 hm2) ⟨50077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142010

namespace Row142011
local instance : Fact (Nat.Prime 614267) := ⟨Elkies28.K28Z002.datum664.prime⟩
noncomputable def split : SplitData 614267 where
  t0 := Elkies28.K28Z002.datum664.translatedRoot
  t1 := Elkies28.K28Z002.datum665.translatedRoot
  t2 := Elkies28.K28Z002.datum666.translatedRoot
  exponent := Elkies28.K28Z002.datum664.exponent
  root0 := Elkies28.K28Z002.datum664.root
  root1 := Elkies28.K28Z002.datum665.root
  root2 := Elkies28.K28Z002.datum666.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50081, by decide⟩ ⟨50082, by decide⟩ ⟨50083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142011) = [(50081, 2), (50082, 2), (50083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum664 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum665 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum666 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum664 (mem250 Elkies28.K28Z002.datum664 hm0) ⟨50081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum665 (mem250 Elkies28.K28Z002.datum665 hm1) ⟨50082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum666 (mem250 Elkies28.K28Z002.datum666 hm2) ⟨50083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142011

namespace Row142012
local instance : Fact (Nat.Prime 614333) := ⟨Elkies28.K28Z002.datum669.prime⟩
noncomputable def split : SplitData 614333 where
  t0 := Elkies28.K28Z002.datum669.translatedRoot
  t1 := Elkies28.K28Z002.datum670.translatedRoot
  t2 := Elkies28.K28Z002.datum671.translatedRoot
  exponent := Elkies28.K28Z002.datum669.exponent
  root0 := Elkies28.K28Z002.datum669.root
  root1 := Elkies28.K28Z002.datum670.root
  root2 := Elkies28.K28Z002.datum671.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50086, by decide⟩ ⟨50087, by decide⟩ ⟨50088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142012) = [(50086, 2), (50087, 2), (50088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum669 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum670 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum671 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum669 (mem250 Elkies28.K28Z002.datum669 hm0) ⟨50086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum670 (mem250 Elkies28.K28Z002.datum670 hm1) ⟨50087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum671 (mem250 Elkies28.K28Z002.datum671 hm2) ⟨50088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142012

namespace Row142013
local instance : Fact (Nat.Prime 614417) := ⟨Elkies28.K28Z002.datum673.prime⟩
noncomputable def split : SplitData 614417 where
  t0 := Elkies28.K28Z002.datum673.translatedRoot
  t1 := Elkies28.K28Z002.datum674.translatedRoot
  t2 := Elkies28.K28Z002.datum675.translatedRoot
  exponent := Elkies28.K28Z002.datum673.exponent
  root0 := Elkies28.K28Z002.datum673.root
  root1 := Elkies28.K28Z002.datum674.root
  root2 := Elkies28.K28Z002.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50090, by decide⟩ ⟨50091, by decide⟩ ⟨50092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142013) = [(50090, 2), (50091, 2), (50092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum673 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum674 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum675 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum673 (mem250 Elkies28.K28Z002.datum673 hm0) ⟨50090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum674 (mem250 Elkies28.K28Z002.datum674 hm1) ⟨50091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum675 (mem250 Elkies28.K28Z002.datum675 hm2) ⟨50092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142013

namespace Row142014
local instance : Fact (Nat.Prime 614623) := ⟨Elkies28.K28Z002.datum684.prime⟩
noncomputable def split : SplitData 614623 where
  t0 := Elkies28.K28Z002.datum684.translatedRoot
  t1 := Elkies28.K28Z002.datum685.translatedRoot
  t2 := Elkies28.K28Z002.datum686.translatedRoot
  exponent := Elkies28.K28Z002.datum684.exponent
  root0 := Elkies28.K28Z002.datum684.root
  root1 := Elkies28.K28Z002.datum685.root
  root2 := Elkies28.K28Z002.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50101, by decide⟩ ⟨50102, by decide⟩ ⟨50103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142014) = [(50101, 2), (50102, 2), (50103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum684 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum685 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum686 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum684 (mem250 Elkies28.K28Z002.datum684 hm0) ⟨50101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum685 (mem250 Elkies28.K28Z002.datum685 hm1) ⟨50102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum686 (mem250 Elkies28.K28Z002.datum686 hm2) ⟨50103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142014

namespace Row142015
local instance : Fact (Nat.Prime 614701) := ⟨Elkies28.K28Z002.datum692.prime⟩
noncomputable def split : SplitData 614701 where
  t0 := Elkies28.K28Z002.datum692.translatedRoot
  t1 := Elkies28.K28Z002.datum693.translatedRoot
  t2 := Elkies28.K28Z002.datum694.translatedRoot
  exponent := Elkies28.K28Z002.datum692.exponent
  root0 := Elkies28.K28Z002.datum692.root
  root1 := Elkies28.K28Z002.datum693.root
  root2 := Elkies28.K28Z002.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50109, by decide⟩ ⟨50110, by decide⟩ ⟨50111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142015) = [(50109, 2), (50110, 2), (50111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum692 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum693 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum694 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum692 (mem250 Elkies28.K28Z002.datum692 hm0) ⟨50109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum693 (mem250 Elkies28.K28Z002.datum693 hm1) ⟨50110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum694 (mem250 Elkies28.K28Z002.datum694 hm2) ⟨50111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142015

namespace Row142016
local instance : Fact (Nat.Prime 614827) := ⟨Elkies28.K28Z002.datum699.prime⟩
noncomputable def split : SplitData 614827 where
  t0 := Elkies28.K28Z002.datum699.translatedRoot
  t1 := Elkies28.K28Z002.datum700.translatedRoot
  t2 := Elkies28.K28Z002.datum701.translatedRoot
  exponent := Elkies28.K28Z002.datum699.exponent
  root0 := Elkies28.K28Z002.datum699.root
  root1 := Elkies28.K28Z002.datum700.root
  root2 := Elkies28.K28Z002.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50116, by decide⟩ ⟨50117, by decide⟩ ⟨50118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142016) = [(50116, 2), (50117, 2), (50118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum699 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum700 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum701 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum699 (mem250 Elkies28.K28Z002.datum699 hm0) ⟨50116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum700 (mem250 Elkies28.K28Z002.datum700 hm1) ⟨50117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum701 (mem250 Elkies28.K28Z002.datum701 hm2) ⟨50118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142016

namespace Row142017
local instance : Fact (Nat.Prime 614851) := ⟨Elkies28.K28Z002.datum704.prime⟩
noncomputable def split : SplitData 614851 where
  t0 := Elkies28.K28Z002.datum704.translatedRoot
  t1 := Elkies28.K28Z002.datum705.translatedRoot
  t2 := Elkies28.K28Z002.datum706.translatedRoot
  exponent := Elkies28.K28Z002.datum704.exponent
  root0 := Elkies28.K28Z002.datum704.root
  root1 := Elkies28.K28Z002.datum705.root
  root2 := Elkies28.K28Z002.datum706.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50121, by decide⟩ ⟨50122, by decide⟩ ⟨50123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142017) = [(50121, 2), (50122, 2), (50123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum704 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum705 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum706 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum704 (mem250 Elkies28.K28Z002.datum704 hm0) ⟨50121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum705 (mem250 Elkies28.K28Z002.datum705 hm1) ⟨50122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum706 (mem250 Elkies28.K28Z002.datum706 hm2) ⟨50123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142017

namespace Row142018
local instance : Fact (Nat.Prime 615067) := ⟨Elkies28.K28Z002.datum713.prime⟩
noncomputable def split : SplitData 615067 where
  t0 := Elkies28.K28Z002.datum713.translatedRoot
  t1 := Elkies28.K28Z002.datum714.translatedRoot
  t2 := Elkies28.K28Z002.datum715.translatedRoot
  exponent := Elkies28.K28Z002.datum713.exponent
  root0 := Elkies28.K28Z002.datum713.root
  root1 := Elkies28.K28Z002.datum714.root
  root2 := Elkies28.K28Z002.datum715.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50130, by decide⟩ ⟨50131, by decide⟩ ⟨50132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142018) = [(50130, 2), (50131, 2), (50132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum713 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum714 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum715 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum713 (mem250 Elkies28.K28Z002.datum713 hm0) ⟨50130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum714 (mem250 Elkies28.K28Z002.datum714 hm1) ⟨50131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum715 (mem250 Elkies28.K28Z002.datum715 hm2) ⟨50132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142018

namespace Row142019
local instance : Fact (Nat.Prime 615299) := ⟨Elkies28.K28Z002.datum723.prime⟩
noncomputable def split : SplitData 615299 where
  t0 := Elkies28.K28Z002.datum723.translatedRoot
  t1 := Elkies28.K28Z002.datum724.translatedRoot
  t2 := Elkies28.K28Z002.datum725.translatedRoot
  exponent := Elkies28.K28Z002.datum723.exponent
  root0 := Elkies28.K28Z002.datum723.root
  root1 := Elkies28.K28Z002.datum724.root
  root2 := Elkies28.K28Z002.datum725.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50140, by decide⟩ ⟨50141, by decide⟩ ⟨50142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142019) = [(50140, 2), (50141, 2), (50142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum723 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum724 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum725 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum723 (mem250 Elkies28.K28Z002.datum723 hm0) ⟨50140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum724 (mem250 Elkies28.K28Z002.datum724 hm1) ⟨50141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum725 (mem250 Elkies28.K28Z002.datum725 hm2) ⟨50142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142019

namespace Row142020
local instance : Fact (Nat.Prime 615337) := ⟨Elkies28.K28Z002.datum726.prime⟩
noncomputable def split : SplitData 615337 where
  t0 := Elkies28.K28Z002.datum726.translatedRoot
  t1 := Elkies28.K28Z002.datum727.translatedRoot
  t2 := Elkies28.K28Z002.datum728.translatedRoot
  exponent := Elkies28.K28Z002.datum726.exponent
  root0 := Elkies28.K28Z002.datum726.root
  root1 := Elkies28.K28Z002.datum727.root
  root2 := Elkies28.K28Z002.datum728.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50143, by decide⟩ ⟨50144, by decide⟩ ⟨50145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142020) = [(50143, 2), (50144, 2), (50145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum726 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum727 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum728 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum726 (mem250 Elkies28.K28Z002.datum726 hm0) ⟨50143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum727 (mem250 Elkies28.K28Z002.datum727 hm1) ⟨50144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum728 (mem250 Elkies28.K28Z002.datum728 hm2) ⟨50145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142020

namespace Row142021
local instance : Fact (Nat.Prime 615473) := ⟨Elkies28.K28Z002.datum735.prime⟩
noncomputable def split : SplitData 615473 where
  t0 := Elkies28.K28Z002.datum735.translatedRoot
  t1 := Elkies28.K28Z002.datum736.translatedRoot
  t2 := Elkies28.K28Z002.datum737.translatedRoot
  exponent := Elkies28.K28Z002.datum735.exponent
  root0 := Elkies28.K28Z002.datum735.root
  root1 := Elkies28.K28Z002.datum736.root
  root2 := Elkies28.K28Z002.datum737.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50152, by decide⟩ ⟨50153, by decide⟩ ⟨50154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142021) = [(50152, 2), (50153, 2), (50154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum735 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum736 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum737 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum735 (mem250 Elkies28.K28Z002.datum735 hm0) ⟨50152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum736 (mem250 Elkies28.K28Z002.datum736 hm1) ⟨50153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum737 (mem250 Elkies28.K28Z002.datum737 hm2) ⟨50154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142021

namespace Row142022
local instance : Fact (Nat.Prime 615709) := ⟨Elkies28.K28Z002.datum750.prime⟩
noncomputable def split : SplitData 615709 where
  t0 := Elkies28.K28Z002.datum750.translatedRoot
  t1 := Elkies28.K28Z002.datum751.translatedRoot
  t2 := Elkies28.K28Z002.datum752.translatedRoot
  exponent := Elkies28.K28Z002.datum750.exponent
  root0 := Elkies28.K28Z002.datum750.root
  root1 := Elkies28.K28Z002.datum751.root
  root2 := Elkies28.K28Z002.datum752.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50167, by decide⟩ ⟨50168, by decide⟩ ⟨50169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142022) = [(50167, 2), (50168, 2), (50169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum750 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum751 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum752 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum750 (mem250 Elkies28.K28Z002.datum750 hm0) ⟨50167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum751 (mem250 Elkies28.K28Z002.datum751 hm1) ⟨50168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum752 (mem250 Elkies28.K28Z002.datum752 hm2) ⟨50169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142022

namespace Row142023
local instance : Fact (Nat.Prime 615731) := ⟨Elkies28.K28Z002.datum754.prime⟩
noncomputable def split : SplitData 615731 where
  t0 := Elkies28.K28Z002.datum754.translatedRoot
  t1 := Elkies28.K28Z002.datum755.translatedRoot
  t2 := Elkies28.K28Z002.datum756.translatedRoot
  exponent := Elkies28.K28Z002.datum754.exponent
  root0 := Elkies28.K28Z002.datum754.root
  root1 := Elkies28.K28Z002.datum755.root
  root2 := Elkies28.K28Z002.datum756.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50171, by decide⟩ ⟨50172, by decide⟩ ⟨50173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142023) = [(50171, 2), (50172, 2), (50173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum754 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum755 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum756 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum754 (mem250 Elkies28.K28Z002.datum754 hm0) ⟨50171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum755 (mem250 Elkies28.K28Z002.datum755 hm1) ⟨50172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum756 (mem250 Elkies28.K28Z002.datum756 hm2) ⟨50173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142023

namespace Row142024
local instance : Fact (Nat.Prime 615749) := ⟨Elkies28.K28Z002.datum757.prime⟩
noncomputable def split : SplitData 615749 where
  t0 := Elkies28.K28Z002.datum757.translatedRoot
  t1 := Elkies28.K28Z002.datum758.translatedRoot
  t2 := Elkies28.K28Z002.datum759.translatedRoot
  exponent := Elkies28.K28Z002.datum757.exponent
  root0 := Elkies28.K28Z002.datum757.root
  root1 := Elkies28.K28Z002.datum758.root
  root2 := Elkies28.K28Z002.datum759.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50174, by decide⟩ ⟨50175, by decide⟩ ⟨50176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142024) = [(50174, 2), (50175, 2), (50176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum757 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum758 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum759 ∈ Elkies28.K28C250.rawData := by simp [Elkies28.K28C250.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum757 (mem250 Elkies28.K28Z002.datum757 hm0) ⟨50174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum758 (mem250 Elkies28.K28Z002.datum758 hm1) ⟨50175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum759 (mem250 Elkies28.K28Z002.datum759 hm2) ⟨50176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142024

namespace Row142025
local instance : Fact (Nat.Prime 616391) := ⟨Elkies28.K28Z002.datum796.prime⟩
noncomputable def split : SplitData 616391 where
  t0 := Elkies28.K28Z002.datum796.translatedRoot
  t1 := Elkies28.K28Z002.datum797.translatedRoot
  t2 := Elkies28.K28Z002.datum798.translatedRoot
  exponent := Elkies28.K28Z002.datum796.exponent
  root0 := Elkies28.K28Z002.datum796.root
  root1 := Elkies28.K28Z002.datum797.root
  root2 := Elkies28.K28Z002.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50213, by decide⟩ ⟨50214, by decide⟩ ⟨50215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142025) = [(50213, 2), (50214, 2), (50215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum796 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum797 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum798 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum796 (mem251 Elkies28.K28Z002.datum796 hm0) ⟨50213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum797 (mem251 Elkies28.K28Z002.datum797 hm1) ⟨50214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum798 (mem251 Elkies28.K28Z002.datum798 hm2) ⟨50215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142025

namespace Row142026
local instance : Fact (Nat.Prime 616433) := ⟨Elkies28.K28Z002.datum800.prime⟩
noncomputable def split : SplitData 616433 where
  t0 := Elkies28.K28Z002.datum800.translatedRoot
  t1 := Elkies28.K28Z002.datum801.translatedRoot
  t2 := Elkies28.K28Z002.datum802.translatedRoot
  exponent := Elkies28.K28Z002.datum800.exponent
  root0 := Elkies28.K28Z002.datum800.root
  root1 := Elkies28.K28Z002.datum801.root
  root2 := Elkies28.K28Z002.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50217, by decide⟩ ⟨50218, by decide⟩ ⟨50219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142026) = [(50217, 2), (50218, 2), (50219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum800 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum801 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum802 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum800 (mem251 Elkies28.K28Z002.datum800 hm0) ⟨50217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum801 (mem251 Elkies28.K28Z002.datum801 hm1) ⟨50218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum802 (mem251 Elkies28.K28Z002.datum802 hm2) ⟨50219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142026

namespace Row142027
local instance : Fact (Nat.Prime 616459) := ⟨Elkies28.K28Z002.datum803.prime⟩
noncomputable def split : SplitData 616459 where
  t0 := Elkies28.K28Z002.datum803.translatedRoot
  t1 := Elkies28.K28Z002.datum804.translatedRoot
  t2 := Elkies28.K28Z002.datum805.translatedRoot
  exponent := Elkies28.K28Z002.datum803.exponent
  root0 := Elkies28.K28Z002.datum803.root
  root1 := Elkies28.K28Z002.datum804.root
  root2 := Elkies28.K28Z002.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50220, by decide⟩ ⟨50221, by decide⟩ ⟨50222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142027) = [(50220, 2), (50221, 2), (50222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum803 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum804 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum805 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum803 (mem251 Elkies28.K28Z002.datum803 hm0) ⟨50220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum804 (mem251 Elkies28.K28Z002.datum804 hm1) ⟨50221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum805 (mem251 Elkies28.K28Z002.datum805 hm2) ⟨50222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142027

namespace Row142028
local instance : Fact (Nat.Prime 616481) := ⟨Elkies28.K28Z002.datum806.prime⟩
noncomputable def split : SplitData 616481 where
  t0 := Elkies28.K28Z002.datum806.translatedRoot
  t1 := Elkies28.K28Z002.datum807.translatedRoot
  t2 := Elkies28.K28Z002.datum808.translatedRoot
  exponent := Elkies28.K28Z002.datum806.exponent
  root0 := Elkies28.K28Z002.datum806.root
  root1 := Elkies28.K28Z002.datum807.root
  root2 := Elkies28.K28Z002.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50223, by decide⟩ ⟨50224, by decide⟩ ⟨50225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142028) = [(50223, 2), (50224, 2), (50225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum806 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum807 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum808 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum806 (mem251 Elkies28.K28Z002.datum806 hm0) ⟨50223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum807 (mem251 Elkies28.K28Z002.datum807 hm1) ⟨50224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum808 (mem251 Elkies28.K28Z002.datum808 hm2) ⟨50225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142028

namespace Row142029
local instance : Fact (Nat.Prime 616489) := ⟨Elkies28.K28Z002.datum809.prime⟩
noncomputable def split : SplitData 616489 where
  t0 := Elkies28.K28Z002.datum809.translatedRoot
  t1 := Elkies28.K28Z002.datum810.translatedRoot
  t2 := Elkies28.K28Z002.datum811.translatedRoot
  exponent := Elkies28.K28Z002.datum809.exponent
  root0 := Elkies28.K28Z002.datum809.root
  root1 := Elkies28.K28Z002.datum810.root
  root2 := Elkies28.K28Z002.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50226, by decide⟩ ⟨50227, by decide⟩ ⟨50228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142029) = [(50226, 2), (50227, 2), (50228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum809 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum810 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum811 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum809 (mem251 Elkies28.K28Z002.datum809 hm0) ⟨50226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum810 (mem251 Elkies28.K28Z002.datum810 hm1) ⟨50227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum811 (mem251 Elkies28.K28Z002.datum811 hm2) ⟨50228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142029

namespace Row142030
local instance : Fact (Nat.Prime 616523) := ⟨Elkies28.K28Z002.datum815.prime⟩
noncomputable def split : SplitData 616523 where
  t0 := Elkies28.K28Z002.datum815.translatedRoot
  t1 := Elkies28.K28Z002.datum816.translatedRoot
  t2 := Elkies28.K28Z002.datum817.translatedRoot
  exponent := Elkies28.K28Z002.datum815.exponent
  root0 := Elkies28.K28Z002.datum815.root
  root1 := Elkies28.K28Z002.datum816.root
  root2 := Elkies28.K28Z002.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50232, by decide⟩ ⟨50233, by decide⟩ ⟨50234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142030) = [(50232, 2), (50233, 2), (50234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum815 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum816 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum817 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum815 (mem251 Elkies28.K28Z002.datum815 hm0) ⟨50232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum816 (mem251 Elkies28.K28Z002.datum816 hm1) ⟨50233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum817 (mem251 Elkies28.K28Z002.datum817 hm2) ⟨50234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142030

namespace Row142031
local instance : Fact (Nat.Prime 616537) := ⟨Elkies28.K28Z002.datum819.prime⟩
noncomputable def split : SplitData 616537 where
  t0 := Elkies28.K28Z002.datum819.translatedRoot
  t1 := Elkies28.K28Z002.datum820.translatedRoot
  t2 := Elkies28.K28Z002.datum821.translatedRoot
  exponent := Elkies28.K28Z002.datum819.exponent
  root0 := Elkies28.K28Z002.datum819.root
  root1 := Elkies28.K28Z002.datum820.root
  root2 := Elkies28.K28Z002.datum821.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50236, by decide⟩ ⟨50237, by decide⟩ ⟨50238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142031) = [(50236, 2), (50237, 2), (50238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum819 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum820 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum821 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum819 (mem251 Elkies28.K28Z002.datum819 hm0) ⟨50236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum820 (mem251 Elkies28.K28Z002.datum820 hm1) ⟨50237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum821 (mem251 Elkies28.K28Z002.datum821 hm2) ⟨50238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142031

namespace Row142032
local instance : Fact (Nat.Prime 616547) := ⟨Elkies28.K28Z002.datum822.prime⟩
noncomputable def split : SplitData 616547 where
  t0 := Elkies28.K28Z002.datum822.translatedRoot
  t1 := Elkies28.K28Z002.datum823.translatedRoot
  t2 := Elkies28.K28Z002.datum824.translatedRoot
  exponent := Elkies28.K28Z002.datum822.exponent
  root0 := Elkies28.K28Z002.datum822.root
  root1 := Elkies28.K28Z002.datum823.root
  root2 := Elkies28.K28Z002.datum824.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50239, by decide⟩ ⟨50240, by decide⟩ ⟨50241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142032) = [(50239, 2), (50240, 2), (50241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum822 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum823 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum824 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum822 (mem251 Elkies28.K28Z002.datum822 hm0) ⟨50239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum823 (mem251 Elkies28.K28Z002.datum823 hm1) ⟨50240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum824 (mem251 Elkies28.K28Z002.datum824 hm2) ⟨50241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142032

namespace Row142033
local instance : Fact (Nat.Prime 616589) := ⟨Elkies28.K28Z002.datum825.prime⟩
noncomputable def split : SplitData 616589 where
  t0 := Elkies28.K28Z002.datum825.translatedRoot
  t1 := Elkies28.K28Z002.datum826.translatedRoot
  t2 := Elkies28.K28Z002.datum827.translatedRoot
  exponent := Elkies28.K28Z002.datum825.exponent
  root0 := Elkies28.K28Z002.datum825.root
  root1 := Elkies28.K28Z002.datum826.root
  root2 := Elkies28.K28Z002.datum827.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50242, by decide⟩ ⟨50243, by decide⟩ ⟨50244, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142033) = [(50242, 2), (50243, 2), (50244, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum825 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum826 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum827 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum825 (mem251 Elkies28.K28Z002.datum825 hm0) ⟨50242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum826 (mem251 Elkies28.K28Z002.datum826 hm1) ⟨50243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum827 (mem251 Elkies28.K28Z002.datum827 hm2) ⟨50244, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142033

namespace Row142034
local instance : Fact (Nat.Prime 616597) := ⟨Elkies28.K28Z002.datum828.prime⟩
noncomputable def split : SplitData 616597 where
  t0 := Elkies28.K28Z002.datum828.translatedRoot
  t1 := Elkies28.K28Z002.datum829.translatedRoot
  t2 := Elkies28.K28Z002.datum830.translatedRoot
  exponent := Elkies28.K28Z002.datum828.exponent
  root0 := Elkies28.K28Z002.datum828.root
  root1 := Elkies28.K28Z002.datum829.root
  root2 := Elkies28.K28Z002.datum830.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50245, by decide⟩ ⟨50246, by decide⟩ ⟨50247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142034) = [(50245, 2), (50246, 2), (50247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum828 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum829 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum830 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum828 (mem251 Elkies28.K28Z002.datum828 hm0) ⟨50245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum829 (mem251 Elkies28.K28Z002.datum829 hm1) ⟨50246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum830 (mem251 Elkies28.K28Z002.datum830 hm2) ⟨50247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142034

namespace Row142035
local instance : Fact (Nat.Prime 616703) := ⟨Elkies28.K28Z002.datum835.prime⟩
noncomputable def split : SplitData 616703 where
  t0 := Elkies28.K28Z002.datum835.translatedRoot
  t1 := Elkies28.K28Z002.datum836.translatedRoot
  t2 := Elkies28.K28Z002.datum837.translatedRoot
  exponent := Elkies28.K28Z002.datum835.exponent
  root0 := Elkies28.K28Z002.datum835.root
  root1 := Elkies28.K28Z002.datum836.root
  root2 := Elkies28.K28Z002.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50252, by decide⟩ ⟨50253, by decide⟩ ⟨50254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142035) = [(50252, 2), (50253, 2), (50254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum835 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum836 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum837 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum835 (mem251 Elkies28.K28Z002.datum835 hm0) ⟨50252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum836 (mem251 Elkies28.K28Z002.datum836 hm1) ⟨50253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum837 (mem251 Elkies28.K28Z002.datum837 hm2) ⟨50254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142035

namespace Row142036
local instance : Fact (Nat.Prime 616741) := ⟨Elkies28.K28Z002.datum839.prime⟩
noncomputable def split : SplitData 616741 where
  t0 := Elkies28.K28Z002.datum839.translatedRoot
  t1 := Elkies28.K28Z002.datum840.translatedRoot
  t2 := Elkies28.K28Z002.datum841.translatedRoot
  exponent := Elkies28.K28Z002.datum839.exponent
  root0 := Elkies28.K28Z002.datum839.root
  root1 := Elkies28.K28Z002.datum840.root
  root2 := Elkies28.K28Z002.datum841.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50256, by decide⟩ ⟨50257, by decide⟩ ⟨50258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142036) = [(50256, 2), (50257, 2), (50258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum839 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum840 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum841 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum839 (mem251 Elkies28.K28Z002.datum839 hm0) ⟨50256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum840 (mem251 Elkies28.K28Z002.datum840 hm1) ⟨50257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum841 (mem251 Elkies28.K28Z002.datum841 hm2) ⟨50258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142036

namespace Row142037
local instance : Fact (Nat.Prime 616757) := ⟨Elkies28.K28Z002.datum842.prime⟩
noncomputable def split : SplitData 616757 where
  t0 := Elkies28.K28Z002.datum842.translatedRoot
  t1 := Elkies28.K28Z002.datum843.translatedRoot
  t2 := Elkies28.K28Z002.datum844.translatedRoot
  exponent := Elkies28.K28Z002.datum842.exponent
  root0 := Elkies28.K28Z002.datum842.root
  root1 := Elkies28.K28Z002.datum843.root
  root2 := Elkies28.K28Z002.datum844.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50259, by decide⟩ ⟨50260, by decide⟩ ⟨50261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142037) = [(50259, 2), (50260, 2), (50261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum842 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum843 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum844 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum842 (mem251 Elkies28.K28Z002.datum842 hm0) ⟨50259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum843 (mem251 Elkies28.K28Z002.datum843 hm1) ⟨50260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum844 (mem251 Elkies28.K28Z002.datum844 hm2) ⟨50261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142037

namespace Row142038
local instance : Fact (Nat.Prime 616793) := ⟨Elkies28.K28Z002.datum848.prime⟩
noncomputable def split : SplitData 616793 where
  t0 := Elkies28.K28Z002.datum848.translatedRoot
  t1 := Elkies28.K28Z002.datum849.translatedRoot
  t2 := Elkies28.K28Z002.datum850.translatedRoot
  exponent := Elkies28.K28Z002.datum848.exponent
  root0 := Elkies28.K28Z002.datum848.root
  root1 := Elkies28.K28Z002.datum849.root
  root2 := Elkies28.K28Z002.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50265, by decide⟩ ⟨50266, by decide⟩ ⟨50267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142038) = [(50265, 2), (50266, 2), (50267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum848 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum849 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum850 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum848 (mem251 Elkies28.K28Z002.datum848 hm0) ⟨50265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum849 (mem251 Elkies28.K28Z002.datum849 hm1) ⟨50266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum850 (mem251 Elkies28.K28Z002.datum850 hm2) ⟨50267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142038

namespace Row142039
local instance : Fact (Nat.Prime 616841) := ⟨Elkies28.K28Z002.datum852.prime⟩
noncomputable def split : SplitData 616841 where
  t0 := Elkies28.K28Z002.datum852.translatedRoot
  t1 := Elkies28.K28Z002.datum853.translatedRoot
  t2 := Elkies28.K28Z002.datum854.translatedRoot
  exponent := Elkies28.K28Z002.datum852.exponent
  root0 := Elkies28.K28Z002.datum852.root
  root1 := Elkies28.K28Z002.datum853.root
  root2 := Elkies28.K28Z002.datum854.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50269, by decide⟩ ⟨50270, by decide⟩ ⟨50271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142039) = [(50269, 2), (50270, 2), (50271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum852 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum853 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum854 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum852 (mem251 Elkies28.K28Z002.datum852 hm0) ⟨50269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum853 (mem251 Elkies28.K28Z002.datum853 hm1) ⟨50270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum854 (mem251 Elkies28.K28Z002.datum854 hm2) ⟨50271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142039

namespace Row142040
local instance : Fact (Nat.Prime 616871) := ⟨Elkies28.K28Z002.datum857.prime⟩
noncomputable def split : SplitData 616871 where
  t0 := Elkies28.K28Z002.datum857.translatedRoot
  t1 := Elkies28.K28Z002.datum858.translatedRoot
  t2 := Elkies28.K28Z002.datum859.translatedRoot
  exponent := Elkies28.K28Z002.datum857.exponent
  root0 := Elkies28.K28Z002.datum857.root
  root1 := Elkies28.K28Z002.datum858.root
  root2 := Elkies28.K28Z002.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50274, by decide⟩ ⟨50275, by decide⟩ ⟨50276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142040) = [(50274, 2), (50275, 2), (50276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum857 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum858 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum859 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum857 (mem251 Elkies28.K28Z002.datum857 hm0) ⟨50274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum858 (mem251 Elkies28.K28Z002.datum858 hm1) ⟨50275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum859 (mem251 Elkies28.K28Z002.datum859 hm2) ⟨50276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142040

namespace Row142041
local instance : Fact (Nat.Prime 617077) := ⟨Elkies28.K28Z002.datum868.prime⟩
noncomputable def split : SplitData 617077 where
  t0 := Elkies28.K28Z002.datum868.translatedRoot
  t1 := Elkies28.K28Z002.datum869.translatedRoot
  t2 := Elkies28.K28Z002.datum870.translatedRoot
  exponent := Elkies28.K28Z002.datum868.exponent
  root0 := Elkies28.K28Z002.datum868.root
  root1 := Elkies28.K28Z002.datum869.root
  root2 := Elkies28.K28Z002.datum870.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50285, by decide⟩ ⟨50286, by decide⟩ ⟨50287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142041) = [(50285, 2), (50286, 2), (50287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum868 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum869 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum870 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum868 (mem251 Elkies28.K28Z002.datum868 hm0) ⟨50285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum869 (mem251 Elkies28.K28Z002.datum869 hm1) ⟨50286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum870 (mem251 Elkies28.K28Z002.datum870 hm2) ⟨50287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142041

namespace Row142042
local instance : Fact (Nat.Prime 617153) := ⟨Elkies28.K28Z002.datum874.prime⟩
noncomputable def split : SplitData 617153 where
  t0 := Elkies28.K28Z002.datum874.translatedRoot
  t1 := Elkies28.K28Z002.datum875.translatedRoot
  t2 := Elkies28.K28Z002.datum876.translatedRoot
  exponent := Elkies28.K28Z002.datum874.exponent
  root0 := Elkies28.K28Z002.datum874.root
  root1 := Elkies28.K28Z002.datum875.root
  root2 := Elkies28.K28Z002.datum876.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50291, by decide⟩ ⟨50292, by decide⟩ ⟨50293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142042) = [(50291, 2), (50292, 2), (50293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum874 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum875 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum876 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum874 (mem251 Elkies28.K28Z002.datum874 hm0) ⟨50291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum875 (mem251 Elkies28.K28Z002.datum875 hm1) ⟨50292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum876 (mem251 Elkies28.K28Z002.datum876 hm2) ⟨50293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142042

namespace Row142043
local instance : Fact (Nat.Prime 617231) := ⟨Elkies28.K28Z002.datum879.prime⟩
noncomputable def split : SplitData 617231 where
  t0 := Elkies28.K28Z002.datum879.translatedRoot
  t1 := Elkies28.K28Z002.datum880.translatedRoot
  t2 := Elkies28.K28Z002.datum881.translatedRoot
  exponent := Elkies28.K28Z002.datum879.exponent
  root0 := Elkies28.K28Z002.datum879.root
  root1 := Elkies28.K28Z002.datum880.root
  root2 := Elkies28.K28Z002.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50296, by decide⟩ ⟨50297, by decide⟩ ⟨50298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142043) = [(50296, 2), (50297, 2), (50298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum879 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum880 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum881 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum879 (mem251 Elkies28.K28Z002.datum879 hm0) ⟨50296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum880 (mem251 Elkies28.K28Z002.datum880 hm1) ⟨50297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum881 (mem251 Elkies28.K28Z002.datum881 hm2) ⟨50298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142043

namespace Row142044
local instance : Fact (Nat.Prime 617237) := ⟨Elkies28.K28Z002.datum882.prime⟩
noncomputable def split : SplitData 617237 where
  t0 := Elkies28.K28Z002.datum882.translatedRoot
  t1 := Elkies28.K28Z002.datum883.translatedRoot
  t2 := Elkies28.K28Z002.datum884.translatedRoot
  exponent := Elkies28.K28Z002.datum882.exponent
  root0 := Elkies28.K28Z002.datum882.root
  root1 := Elkies28.K28Z002.datum883.root
  root2 := Elkies28.K28Z002.datum884.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50299, by decide⟩ ⟨50300, by decide⟩ ⟨50301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142044) = [(50299, 2), (50300, 2), (50301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum882 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum883 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum884 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum882 (mem251 Elkies28.K28Z002.datum882 hm0) ⟨50299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum883 (mem251 Elkies28.K28Z002.datum883 hm1) ⟨50300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum884 (mem251 Elkies28.K28Z002.datum884 hm2) ⟨50301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142044

namespace Row142045
local instance : Fact (Nat.Prime 617257) := ⟨Elkies28.K28Z002.datum885.prime⟩
noncomputable def split : SplitData 617257 where
  t0 := Elkies28.K28Z002.datum885.translatedRoot
  t1 := Elkies28.K28Z002.datum886.translatedRoot
  t2 := Elkies28.K28Z002.datum887.translatedRoot
  exponent := Elkies28.K28Z002.datum885.exponent
  root0 := Elkies28.K28Z002.datum885.root
  root1 := Elkies28.K28Z002.datum886.root
  root2 := Elkies28.K28Z002.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50302, by decide⟩ ⟨50303, by decide⟩ ⟨50304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142045) = [(50302, 2), (50303, 2), (50304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum885 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum886 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum887 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum885 (mem251 Elkies28.K28Z002.datum885 hm0) ⟨50302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum886 (mem251 Elkies28.K28Z002.datum886 hm1) ⟨50303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum887 (mem251 Elkies28.K28Z002.datum887 hm2) ⟨50304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142045

namespace Row142046
local instance : Fact (Nat.Prime 617339) := ⟨Elkies28.K28Z002.datum890.prime⟩
noncomputable def split : SplitData 617339 where
  t0 := Elkies28.K28Z002.datum890.translatedRoot
  t1 := Elkies28.K28Z002.datum891.translatedRoot
  t2 := Elkies28.K28Z002.datum892.translatedRoot
  exponent := Elkies28.K28Z002.datum890.exponent
  root0 := Elkies28.K28Z002.datum890.root
  root1 := Elkies28.K28Z002.datum891.root
  root2 := Elkies28.K28Z002.datum892.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50307, by decide⟩ ⟨50308, by decide⟩ ⟨50309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142046) = [(50307, 2), (50308, 2), (50309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum890 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum891 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum892 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum890 (mem251 Elkies28.K28Z002.datum890 hm0) ⟨50307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum891 (mem251 Elkies28.K28Z002.datum891 hm1) ⟨50308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum892 (mem251 Elkies28.K28Z002.datum892 hm2) ⟨50309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142046

namespace Row142047
local instance : Fact (Nat.Prime 617341) := ⟨Elkies28.K28Z002.datum893.prime⟩
noncomputable def split : SplitData 617341 where
  t0 := Elkies28.K28Z002.datum893.translatedRoot
  t1 := Elkies28.K28Z002.datum894.translatedRoot
  t2 := Elkies28.K28Z002.datum895.translatedRoot
  exponent := Elkies28.K28Z002.datum893.exponent
  root0 := Elkies28.K28Z002.datum893.root
  root1 := Elkies28.K28Z002.datum894.root
  root2 := Elkies28.K28Z002.datum895.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨50310, by decide⟩ ⟨50311, by decide⟩ ⟨50312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142047) = [(50310, 2), (50311, 2), (50312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum893 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum894 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum895 ∈ Elkies28.K28C251.rawData := by simp [Elkies28.K28C251.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum893 (mem251 Elkies28.K28Z002.datum893 hm0) ⟨50310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum894 (mem251 Elkies28.K28Z002.datum894 hm1) ⟨50311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum895 (mem251 Elkies28.K28Z002.datum895 hm2) ⟨50312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142047

def part000 : List (Fin 149155) := [rowFin 141948, rowFin 141949, rowFin 141950, rowFin 141951, rowFin 141952, rowFin 141953, rowFin 141954, rowFin 141955, rowFin 141956, rowFin 141957]

def part001 : List (Fin 149155) := [rowFin 141958, rowFin 141959, rowFin 141960, rowFin 141961, rowFin 141962, rowFin 141963, rowFin 141964, rowFin 141965, rowFin 141966, rowFin 141967]

def part002 : List (Fin 149155) := [rowFin 141968, rowFin 141969, rowFin 141970, rowFin 141971, rowFin 141972, rowFin 141973, rowFin 141974, rowFin 141975, rowFin 141976, rowFin 141977]

def part003 : List (Fin 149155) := [rowFin 141978, rowFin 141979, rowFin 141980, rowFin 141981, rowFin 141982, rowFin 141983, rowFin 141984, rowFin 141985, rowFin 141986, rowFin 141987]

def part004 : List (Fin 149155) := [rowFin 141988, rowFin 141989, rowFin 141990, rowFin 141991, rowFin 141992, rowFin 141993, rowFin 141994, rowFin 141995, rowFin 141996, rowFin 141997]

def part005 : List (Fin 149155) := [rowFin 141998, rowFin 141999, rowFin 142000, rowFin 142001, rowFin 142002, rowFin 142003, rowFin 142004, rowFin 142005, rowFin 142006, rowFin 142007]

def part006 : List (Fin 149155) := [rowFin 142008, rowFin 142009, rowFin 142010, rowFin 142011, rowFin 142012, rowFin 142013, rowFin 142014, rowFin 142015, rowFin 142016, rowFin 142017]

def part007 : List (Fin 149155) := [rowFin 142018, rowFin 142019, rowFin 142020, rowFin 142021, rowFin 142022, rowFin 142023, rowFin 142024, rowFin 142025, rowFin 142026, rowFin 142027]

def part008 : List (Fin 149155) := [rowFin 142028, rowFin 142029, rowFin 142030, rowFin 142031, rowFin 142032, rowFin 142033, rowFin 142034, rowFin 142035, rowFin 142036, rowFin 142037]

def part009 : List (Fin 149155) := [rowFin 142038, rowFin 142039, rowFin 142040, rowFin 142041, rowFin 142042, rowFin 142043, rowFin 142044, rowFin 142045, rowFin 142046, rowFin 142047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141948.done (And.intro Row141949.done (And.intro Row141950.done (And.intro Row141951.done (And.intro Row141952.done (And.intro Row141953.done (And.intro Row141954.done (And.intro Row141955.done (And.intro Row141956.done (Row141957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141958.done (And.intro Row141959.done (And.intro Row141960.done (And.intro Row141961.done (And.intro Row141962.done (And.intro Row141963.done (And.intro Row141964.done (And.intro Row141965.done (And.intro Row141966.done (Row141967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141968.done (And.intro Row141969.done (And.intro Row141970.done (And.intro Row141971.done (And.intro Row141972.done (And.intro Row141973.done (And.intro Row141974.done (And.intro Row141975.done (And.intro Row141976.done (Row141977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141978.done (And.intro Row141979.done (And.intro Row141980.done (And.intro Row141981.done (And.intro Row141982.done (And.intro Row141983.done (And.intro Row141984.done (And.intro Row141985.done (And.intro Row141986.done (Row141987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141988.done (And.intro Row141989.done (And.intro Row141990.done (And.intro Row141991.done (And.intro Row141992.done (And.intro Row141993.done (And.intro Row141994.done (And.intro Row141995.done (And.intro Row141996.done (Row141997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141998.done (And.intro Row141999.done (And.intro Row142000.done (And.intro Row142001.done (And.intro Row142002.done (And.intro Row142003.done (And.intro Row142004.done (And.intro Row142005.done (And.intro Row142006.done (Row142007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142008.done (And.intro Row142009.done (And.intro Row142010.done (And.intro Row142011.done (And.intro Row142012.done (And.intro Row142013.done (And.intro Row142014.done (And.intro Row142015.done (And.intro Row142016.done (Row142017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142018.done (And.intro Row142019.done (And.intro Row142020.done (And.intro Row142021.done (And.intro Row142022.done (And.intro Row142023.done (And.intro Row142024.done (And.intro Row142025.done (And.intro Row142026.done (Row142027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142028.done (And.intro Row142029.done (And.intro Row142030.done (And.intro Row142031.done (And.intro Row142032.done (And.intro Row142033.done (And.intro Row142034.done (And.intro Row142035.done (And.intro Row142036.done (Row142037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142038.done (And.intro Row142039.done (And.intro Row142040.done (And.intro Row142041.done (And.intro Row142042.done (And.intro Row142043.done (And.intro Row142044.done (And.intro Row142045.done (And.intro Row142046.done (Row142047.done)))))))))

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
end Elkies28.ScalarShards.G084
