import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R083
import roots.K28R084
import roots.K28R085
import roots.K28R086

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G029
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem083 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C083.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem084 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C084.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem085 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C085.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem086 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C086.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row136448
local instance : Fact (Nat.Prime 184351) := ⟨Elkies28.K28R083.datum143.prime⟩
noncomputable def split : SplitData 184351 where
  t0 := Elkies28.K28R083.datum143.translatedRoot
  t1 := Elkies28.K28R083.datum144.translatedRoot
  t2 := Elkies28.K28R083.datum145.translatedRoot
  exponent := Elkies28.K28R083.datum143.exponent
  root0 := Elkies28.K28R083.datum143.root
  root1 := Elkies28.K28R083.datum144.root
  root2 := Elkies28.K28R083.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16760, by decide⟩ ⟨16761, by decide⟩ ⟨16762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136448) = [(16760, 2), (16761, 2), (16762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum143 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum144 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum145 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum143 (mem083 Elkies28.K28R083.datum143 hm0) ⟨16760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum144 (mem083 Elkies28.K28R083.datum144 hm1) ⟨16761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum145 (mem083 Elkies28.K28R083.datum145 hm2) ⟨16762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136448

namespace Row136449
local instance : Fact (Nat.Prime 184463) := ⟨Elkies28.K28R083.datum149.prime⟩
noncomputable def split : SplitData 184463 where
  t0 := Elkies28.K28R083.datum149.translatedRoot
  t1 := Elkies28.K28R083.datum150.translatedRoot
  t2 := Elkies28.K28R083.datum151.translatedRoot
  exponent := Elkies28.K28R083.datum149.exponent
  root0 := Elkies28.K28R083.datum149.root
  root1 := Elkies28.K28R083.datum150.root
  root2 := Elkies28.K28R083.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16766, by decide⟩ ⟨16767, by decide⟩ ⟨16768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136449) = [(16766, 2), (16767, 2), (16768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum149 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum150 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum151 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum149 (mem083 Elkies28.K28R083.datum149 hm0) ⟨16766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum150 (mem083 Elkies28.K28R083.datum150 hm1) ⟨16767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum151 (mem083 Elkies28.K28R083.datum151 hm2) ⟨16768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136449

namespace Row136450
local instance : Fact (Nat.Prime 184477) := ⟨Elkies28.K28R083.datum152.prime⟩
noncomputable def split : SplitData 184477 where
  t0 := Elkies28.K28R083.datum152.translatedRoot
  t1 := Elkies28.K28R083.datum153.translatedRoot
  t2 := Elkies28.K28R083.datum154.translatedRoot
  exponent := Elkies28.K28R083.datum152.exponent
  root0 := Elkies28.K28R083.datum152.root
  root1 := Elkies28.K28R083.datum153.root
  root2 := Elkies28.K28R083.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16769, by decide⟩ ⟨16770, by decide⟩ ⟨16771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136450) = [(16769, 2), (16770, 2), (16771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum152 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum153 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum154 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum152 (mem083 Elkies28.K28R083.datum152 hm0) ⟨16769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum153 (mem083 Elkies28.K28R083.datum153 hm1) ⟨16770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum154 (mem083 Elkies28.K28R083.datum154 hm2) ⟨16771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136450

namespace Row136451
local instance : Fact (Nat.Prime 184571) := ⟨Elkies28.K28R083.datum160.prime⟩
noncomputable def split : SplitData 184571 where
  t0 := Elkies28.K28R083.datum160.translatedRoot
  t1 := Elkies28.K28R083.datum161.translatedRoot
  t2 := Elkies28.K28R083.datum162.translatedRoot
  exponent := Elkies28.K28R083.datum160.exponent
  root0 := Elkies28.K28R083.datum160.root
  root1 := Elkies28.K28R083.datum161.root
  root2 := Elkies28.K28R083.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16777, by decide⟩ ⟨16778, by decide⟩ ⟨16779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136451) = [(16777, 2), (16778, 2), (16779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum160 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum161 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum162 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum160 (mem083 Elkies28.K28R083.datum160 hm0) ⟨16777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum161 (mem083 Elkies28.K28R083.datum161 hm1) ⟨16778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum162 (mem083 Elkies28.K28R083.datum162 hm2) ⟨16779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136451

namespace Row136452
local instance : Fact (Nat.Prime 184703) := ⟨Elkies28.K28R083.datum171.prime⟩
noncomputable def split : SplitData 184703 where
  t0 := Elkies28.K28R083.datum171.translatedRoot
  t1 := Elkies28.K28R083.datum172.translatedRoot
  t2 := Elkies28.K28R083.datum173.translatedRoot
  exponent := Elkies28.K28R083.datum171.exponent
  root0 := Elkies28.K28R083.datum171.root
  root1 := Elkies28.K28R083.datum172.root
  root2 := Elkies28.K28R083.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16788, by decide⟩ ⟨16789, by decide⟩ ⟨16790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136452) = [(16788, 2), (16789, 2), (16790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum171 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum172 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum173 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum171 (mem083 Elkies28.K28R083.datum171 hm0) ⟨16788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum172 (mem083 Elkies28.K28R083.datum172 hm1) ⟨16789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum173 (mem083 Elkies28.K28R083.datum173 hm2) ⟨16790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136452

namespace Row136453
local instance : Fact (Nat.Prime 184711) := ⟨Elkies28.K28R083.datum174.prime⟩
noncomputable def split : SplitData 184711 where
  t0 := Elkies28.K28R083.datum174.translatedRoot
  t1 := Elkies28.K28R083.datum175.translatedRoot
  t2 := Elkies28.K28R083.datum176.translatedRoot
  exponent := Elkies28.K28R083.datum174.exponent
  root0 := Elkies28.K28R083.datum174.root
  root1 := Elkies28.K28R083.datum175.root
  root2 := Elkies28.K28R083.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16791, by decide⟩ ⟨16792, by decide⟩ ⟨16793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136453) = [(16791, 2), (16792, 2), (16793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum174 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum175 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum176 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum174 (mem083 Elkies28.K28R083.datum174 hm0) ⟨16791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum175 (mem083 Elkies28.K28R083.datum175 hm1) ⟨16792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum176 (mem083 Elkies28.K28R083.datum176 hm2) ⟨16793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136453

namespace Row136454
local instance : Fact (Nat.Prime 184823) := ⟨Elkies28.K28R083.datum182.prime⟩
noncomputable def split : SplitData 184823 where
  t0 := Elkies28.K28R083.datum182.translatedRoot
  t1 := Elkies28.K28R083.datum183.translatedRoot
  t2 := Elkies28.K28R083.datum184.translatedRoot
  exponent := Elkies28.K28R083.datum182.exponent
  root0 := Elkies28.K28R083.datum182.root
  root1 := Elkies28.K28R083.datum183.root
  root2 := Elkies28.K28R083.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16799, by decide⟩ ⟨16800, by decide⟩ ⟨16801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136454) = [(16799, 2), (16800, 2), (16801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum182 ∈ Elkies28.K28C083.rawData := by simp [Elkies28.K28C083.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum183 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum184 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum182 (mem083 Elkies28.K28R083.datum182 hm0) ⟨16799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum183 (mem084 Elkies28.K28R083.datum183 hm1) ⟨16800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum184 (mem084 Elkies28.K28R083.datum184 hm2) ⟨16801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136454

namespace Row136455
local instance : Fact (Nat.Prime 184843) := ⟨Elkies28.K28R083.datum187.prime⟩
noncomputable def split : SplitData 184843 where
  t0 := Elkies28.K28R083.datum187.translatedRoot
  t1 := Elkies28.K28R083.datum188.translatedRoot
  t2 := Elkies28.K28R083.datum189.translatedRoot
  exponent := Elkies28.K28R083.datum187.exponent
  root0 := Elkies28.K28R083.datum187.root
  root1 := Elkies28.K28R083.datum188.root
  root2 := Elkies28.K28R083.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16804, by decide⟩ ⟨16805, by decide⟩ ⟨16806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136455) = [(16804, 2), (16805, 2), (16806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum187 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum188 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum189 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum187 (mem084 Elkies28.K28R083.datum187 hm0) ⟨16804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum188 (mem084 Elkies28.K28R083.datum188 hm1) ⟨16805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum189 (mem084 Elkies28.K28R083.datum189 hm2) ⟨16806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136455

namespace Row136456
local instance : Fact (Nat.Prime 184879) := ⟨Elkies28.K28R083.datum190.prime⟩
noncomputable def split : SplitData 184879 where
  t0 := Elkies28.K28R083.datum190.translatedRoot
  t1 := Elkies28.K28R083.datum191.translatedRoot
  t2 := Elkies28.K28R083.datum192.translatedRoot
  exponent := Elkies28.K28R083.datum190.exponent
  root0 := Elkies28.K28R083.datum190.root
  root1 := Elkies28.K28R083.datum191.root
  root2 := Elkies28.K28R083.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16807, by decide⟩ ⟨16808, by decide⟩ ⟨16809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136456) = [(16807, 2), (16808, 2), (16809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum190 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum191 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum192 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum190 (mem084 Elkies28.K28R083.datum190 hm0) ⟨16807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum191 (mem084 Elkies28.K28R083.datum191 hm1) ⟨16808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R083.datum192 (mem084 Elkies28.K28R083.datum192 hm2) ⟨16809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136456

namespace Row136457
local instance : Fact (Nat.Prime 184997) := ⟨Elkies28.K28R083.datum199.prime⟩
noncomputable def split : SplitData 184997 where
  t0 := Elkies28.K28R083.datum199.translatedRoot
  t1 := Elkies28.K28R084.datum000.translatedRoot
  t2 := Elkies28.K28R084.datum001.translatedRoot
  exponent := Elkies28.K28R083.datum199.exponent
  root0 := Elkies28.K28R083.datum199.root
  root1 := Elkies28.K28R084.datum000.root
  root2 := Elkies28.K28R084.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16816, by decide⟩ ⟨16817, by decide⟩ ⟨16818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136457) = [(16816, 2), (16817, 2), (16818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R083.datum199 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum000 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum001 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R083.datum199 (mem084 Elkies28.K28R083.datum199 hm0) ⟨16816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum000 (mem084 Elkies28.K28R084.datum000 hm1) ⟨16817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum001 (mem084 Elkies28.K28R084.datum001 hm2) ⟨16818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136457

namespace Row136458
local instance : Fact (Nat.Prime 185057) := ⟨Elkies28.K28R084.datum004.prime⟩
noncomputable def split : SplitData 185057 where
  t0 := Elkies28.K28R084.datum004.translatedRoot
  t1 := Elkies28.K28R084.datum005.translatedRoot
  t2 := Elkies28.K28R084.datum006.translatedRoot
  exponent := Elkies28.K28R084.datum004.exponent
  root0 := Elkies28.K28R084.datum004.root
  root1 := Elkies28.K28R084.datum005.root
  root2 := Elkies28.K28R084.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16821, by decide⟩ ⟨16822, by decide⟩ ⟨16823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136458) = [(16821, 2), (16822, 2), (16823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum004 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum005 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum006 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum004 (mem084 Elkies28.K28R084.datum004 hm0) ⟨16821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum005 (mem084 Elkies28.K28R084.datum005 hm1) ⟨16822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum006 (mem084 Elkies28.K28R084.datum006 hm2) ⟨16823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136458

namespace Row136459
local instance : Fact (Nat.Prime 185149) := ⟨Elkies28.K28R084.datum011.prime⟩
noncomputable def split : SplitData 185149 where
  t0 := Elkies28.K28R084.datum011.translatedRoot
  t1 := Elkies28.K28R084.datum012.translatedRoot
  t2 := Elkies28.K28R084.datum013.translatedRoot
  exponent := Elkies28.K28R084.datum011.exponent
  root0 := Elkies28.K28R084.datum011.root
  root1 := Elkies28.K28R084.datum012.root
  root2 := Elkies28.K28R084.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16828, by decide⟩ ⟨16829, by decide⟩ ⟨16830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136459) = [(16828, 2), (16829, 2), (16830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum011 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum012 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum013 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum011 (mem084 Elkies28.K28R084.datum011 hm0) ⟨16828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum012 (mem084 Elkies28.K28R084.datum012 hm1) ⟨16829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum013 (mem084 Elkies28.K28R084.datum013 hm2) ⟨16830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136459

namespace Row136460
local instance : Fact (Nat.Prime 185183) := ⟨Elkies28.K28R084.datum017.prime⟩
noncomputable def split : SplitData 185183 where
  t0 := Elkies28.K28R084.datum017.translatedRoot
  t1 := Elkies28.K28R084.datum018.translatedRoot
  t2 := Elkies28.K28R084.datum019.translatedRoot
  exponent := Elkies28.K28R084.datum017.exponent
  root0 := Elkies28.K28R084.datum017.root
  root1 := Elkies28.K28R084.datum018.root
  root2 := Elkies28.K28R084.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16834, by decide⟩ ⟨16835, by decide⟩ ⟨16836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136460) = [(16834, 2), (16835, 2), (16836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum017 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum018 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum019 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum017 (mem084 Elkies28.K28R084.datum017 hm0) ⟨16834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum018 (mem084 Elkies28.K28R084.datum018 hm1) ⟨16835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum019 (mem084 Elkies28.K28R084.datum019 hm2) ⟨16836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136460

namespace Row136461
local instance : Fact (Nat.Prime 185309) := ⟨Elkies28.K28R084.datum024.prime⟩
noncomputable def split : SplitData 185309 where
  t0 := Elkies28.K28R084.datum024.translatedRoot
  t1 := Elkies28.K28R084.datum025.translatedRoot
  t2 := Elkies28.K28R084.datum026.translatedRoot
  exponent := Elkies28.K28R084.datum024.exponent
  root0 := Elkies28.K28R084.datum024.root
  root1 := Elkies28.K28R084.datum025.root
  root2 := Elkies28.K28R084.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16841, by decide⟩ ⟨16842, by decide⟩ ⟨16843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136461) = [(16841, 2), (16842, 2), (16843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum024 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum025 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum026 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum024 (mem084 Elkies28.K28R084.datum024 hm0) ⟨16841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum025 (mem084 Elkies28.K28R084.datum025 hm1) ⟨16842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum026 (mem084 Elkies28.K28R084.datum026 hm2) ⟨16843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136461

namespace Row136462
local instance : Fact (Nat.Prime 185323) := ⟨Elkies28.K28R084.datum027.prime⟩
noncomputable def split : SplitData 185323 where
  t0 := Elkies28.K28R084.datum027.translatedRoot
  t1 := Elkies28.K28R084.datum028.translatedRoot
  t2 := Elkies28.K28R084.datum029.translatedRoot
  exponent := Elkies28.K28R084.datum027.exponent
  root0 := Elkies28.K28R084.datum027.root
  root1 := Elkies28.K28R084.datum028.root
  root2 := Elkies28.K28R084.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16844, by decide⟩ ⟨16845, by decide⟩ ⟨16846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136462) = [(16844, 2), (16845, 2), (16846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum027 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum028 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum029 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum027 (mem084 Elkies28.K28R084.datum027 hm0) ⟨16844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum028 (mem084 Elkies28.K28R084.datum028 hm1) ⟨16845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum029 (mem084 Elkies28.K28R084.datum029 hm2) ⟨16846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136462

namespace Row136463
local instance : Fact (Nat.Prime 185467) := ⟨Elkies28.K28R084.datum036.prime⟩
noncomputable def split : SplitData 185467 where
  t0 := Elkies28.K28R084.datum036.translatedRoot
  t1 := Elkies28.K28R084.datum037.translatedRoot
  t2 := Elkies28.K28R084.datum038.translatedRoot
  exponent := Elkies28.K28R084.datum036.exponent
  root0 := Elkies28.K28R084.datum036.root
  root1 := Elkies28.K28R084.datum037.root
  root2 := Elkies28.K28R084.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16853, by decide⟩ ⟨16854, by decide⟩ ⟨16855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136463) = [(16853, 2), (16854, 2), (16855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum036 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum037 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum038 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum036 (mem084 Elkies28.K28R084.datum036 hm0) ⟨16853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum037 (mem084 Elkies28.K28R084.datum037 hm1) ⟨16854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum038 (mem084 Elkies28.K28R084.datum038 hm2) ⟨16855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136463

namespace Row136464
local instance : Fact (Nat.Prime 185483) := ⟨Elkies28.K28R084.datum040.prime⟩
noncomputable def split : SplitData 185483 where
  t0 := Elkies28.K28R084.datum040.translatedRoot
  t1 := Elkies28.K28R084.datum041.translatedRoot
  t2 := Elkies28.K28R084.datum042.translatedRoot
  exponent := Elkies28.K28R084.datum040.exponent
  root0 := Elkies28.K28R084.datum040.root
  root1 := Elkies28.K28R084.datum041.root
  root2 := Elkies28.K28R084.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16857, by decide⟩ ⟨16858, by decide⟩ ⟨16859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136464) = [(16857, 2), (16858, 2), (16859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum040 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum041 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum042 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum040 (mem084 Elkies28.K28R084.datum040 hm0) ⟨16857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum041 (mem084 Elkies28.K28R084.datum041 hm1) ⟨16858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum042 (mem084 Elkies28.K28R084.datum042 hm2) ⟨16859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136464

namespace Row136465
local instance : Fact (Nat.Prime 185491) := ⟨Elkies28.K28R084.datum043.prime⟩
noncomputable def split : SplitData 185491 where
  t0 := Elkies28.K28R084.datum043.translatedRoot
  t1 := Elkies28.K28R084.datum044.translatedRoot
  t2 := Elkies28.K28R084.datum045.translatedRoot
  exponent := Elkies28.K28R084.datum043.exponent
  root0 := Elkies28.K28R084.datum043.root
  root1 := Elkies28.K28R084.datum044.root
  root2 := Elkies28.K28R084.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16860, by decide⟩ ⟨16861, by decide⟩ ⟨16862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136465) = [(16860, 2), (16861, 2), (16862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum043 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum044 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum045 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum043 (mem084 Elkies28.K28R084.datum043 hm0) ⟨16860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum044 (mem084 Elkies28.K28R084.datum044 hm1) ⟨16861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum045 (mem084 Elkies28.K28R084.datum045 hm2) ⟨16862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136465

namespace Row136466
local instance : Fact (Nat.Prime 185519) := ⟨Elkies28.K28R084.datum046.prime⟩
noncomputable def split : SplitData 185519 where
  t0 := Elkies28.K28R084.datum046.translatedRoot
  t1 := Elkies28.K28R084.datum047.translatedRoot
  t2 := Elkies28.K28R084.datum048.translatedRoot
  exponent := Elkies28.K28R084.datum046.exponent
  root0 := Elkies28.K28R084.datum046.root
  root1 := Elkies28.K28R084.datum047.root
  root2 := Elkies28.K28R084.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16863, by decide⟩ ⟨16864, by decide⟩ ⟨16865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136466) = [(16863, 2), (16864, 2), (16865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum046 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum047 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum048 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum046 (mem084 Elkies28.K28R084.datum046 hm0) ⟨16863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum047 (mem084 Elkies28.K28R084.datum047 hm1) ⟨16864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum048 (mem084 Elkies28.K28R084.datum048 hm2) ⟨16865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136466

namespace Row136467
local instance : Fact (Nat.Prime 185567) := ⟨Elkies28.K28R084.datum053.prime⟩
noncomputable def split : SplitData 185567 where
  t0 := Elkies28.K28R084.datum053.translatedRoot
  t1 := Elkies28.K28R084.datum054.translatedRoot
  t2 := Elkies28.K28R084.datum055.translatedRoot
  exponent := Elkies28.K28R084.datum053.exponent
  root0 := Elkies28.K28R084.datum053.root
  root1 := Elkies28.K28R084.datum054.root
  root2 := Elkies28.K28R084.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16870, by decide⟩ ⟨16871, by decide⟩ ⟨16872, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136467) = [(16870, 2), (16871, 2), (16872, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum053 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum054 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum055 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum053 (mem084 Elkies28.K28R084.datum053 hm0) ⟨16870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum054 (mem084 Elkies28.K28R084.datum054 hm1) ⟨16871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum055 (mem084 Elkies28.K28R084.datum055 hm2) ⟨16872, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136467

namespace Row136468
local instance : Fact (Nat.Prime 185569) := ⟨Elkies28.K28R084.datum056.prime⟩
noncomputable def split : SplitData 185569 where
  t0 := Elkies28.K28R084.datum056.translatedRoot
  t1 := Elkies28.K28R084.datum057.translatedRoot
  t2 := Elkies28.K28R084.datum058.translatedRoot
  exponent := Elkies28.K28R084.datum056.exponent
  root0 := Elkies28.K28R084.datum056.root
  root1 := Elkies28.K28R084.datum057.root
  root2 := Elkies28.K28R084.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16873, by decide⟩ ⟨16874, by decide⟩ ⟨16875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136468) = [(16873, 2), (16874, 2), (16875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum056 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum057 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum058 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum056 (mem084 Elkies28.K28R084.datum056 hm0) ⟨16873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum057 (mem084 Elkies28.K28R084.datum057 hm1) ⟨16874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum058 (mem084 Elkies28.K28R084.datum058 hm2) ⟨16875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136468

namespace Row136469
local instance : Fact (Nat.Prime 185767) := ⟨Elkies28.K28R084.datum071.prime⟩
noncomputable def split : SplitData 185767 where
  t0 := Elkies28.K28R084.datum071.translatedRoot
  t1 := Elkies28.K28R084.datum072.translatedRoot
  t2 := Elkies28.K28R084.datum073.translatedRoot
  exponent := Elkies28.K28R084.datum071.exponent
  root0 := Elkies28.K28R084.datum071.root
  root1 := Elkies28.K28R084.datum072.root
  root2 := Elkies28.K28R084.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16888, by decide⟩ ⟨16889, by decide⟩ ⟨16890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136469) = [(16888, 2), (16889, 2), (16890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum071 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum072 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum073 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum071 (mem084 Elkies28.K28R084.datum071 hm0) ⟨16888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum072 (mem084 Elkies28.K28R084.datum072 hm1) ⟨16889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum073 (mem084 Elkies28.K28R084.datum073 hm2) ⟨16890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136469

namespace Row136470
local instance : Fact (Nat.Prime 185797) := ⟨Elkies28.K28R084.datum074.prime⟩
noncomputable def split : SplitData 185797 where
  t0 := Elkies28.K28R084.datum074.translatedRoot
  t1 := Elkies28.K28R084.datum075.translatedRoot
  t2 := Elkies28.K28R084.datum076.translatedRoot
  exponent := Elkies28.K28R084.datum074.exponent
  root0 := Elkies28.K28R084.datum074.root
  root1 := Elkies28.K28R084.datum075.root
  root2 := Elkies28.K28R084.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16891, by decide⟩ ⟨16892, by decide⟩ ⟨16893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136470) = [(16891, 2), (16892, 2), (16893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum074 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum075 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum076 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum074 (mem084 Elkies28.K28R084.datum074 hm0) ⟨16891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum075 (mem084 Elkies28.K28R084.datum075 hm1) ⟨16892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum076 (mem084 Elkies28.K28R084.datum076 hm2) ⟨16893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136470

namespace Row136471
local instance : Fact (Nat.Prime 185903) := ⟨Elkies28.K28R084.datum083.prime⟩
noncomputable def split : SplitData 185903 where
  t0 := Elkies28.K28R084.datum083.translatedRoot
  t1 := Elkies28.K28R084.datum084.translatedRoot
  t2 := Elkies28.K28R084.datum085.translatedRoot
  exponent := Elkies28.K28R084.datum083.exponent
  root0 := Elkies28.K28R084.datum083.root
  root1 := Elkies28.K28R084.datum084.root
  root2 := Elkies28.K28R084.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16900, by decide⟩ ⟨16901, by decide⟩ ⟨16902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136471) = [(16900, 2), (16901, 2), (16902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum083 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum084 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum085 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum083 (mem084 Elkies28.K28R084.datum083 hm0) ⟨16900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum084 (mem084 Elkies28.K28R084.datum084 hm1) ⟨16901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum085 (mem084 Elkies28.K28R084.datum085 hm2) ⟨16902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136471

namespace Row136472
local instance : Fact (Nat.Prime 185987) := ⟨Elkies28.K28R084.datum090.prime⟩
noncomputable def split : SplitData 185987 where
  t0 := Elkies28.K28R084.datum090.translatedRoot
  t1 := Elkies28.K28R084.datum091.translatedRoot
  t2 := Elkies28.K28R084.datum092.translatedRoot
  exponent := Elkies28.K28R084.datum090.exponent
  root0 := Elkies28.K28R084.datum090.root
  root1 := Elkies28.K28R084.datum091.root
  root2 := Elkies28.K28R084.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16907, by decide⟩ ⟨16908, by decide⟩ ⟨16909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136472) = [(16907, 2), (16908, 2), (16909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum090 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum091 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum092 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum090 (mem084 Elkies28.K28R084.datum090 hm0) ⟨16907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum091 (mem084 Elkies28.K28R084.datum091 hm1) ⟨16908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum092 (mem084 Elkies28.K28R084.datum092 hm2) ⟨16909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136472

namespace Row136473
local instance : Fact (Nat.Prime 186071) := ⟨Elkies28.K28R084.datum099.prime⟩
noncomputable def split : SplitData 186071 where
  t0 := Elkies28.K28R084.datum099.translatedRoot
  t1 := Elkies28.K28R084.datum100.translatedRoot
  t2 := Elkies28.K28R084.datum101.translatedRoot
  exponent := Elkies28.K28R084.datum099.exponent
  root0 := Elkies28.K28R084.datum099.root
  root1 := Elkies28.K28R084.datum100.root
  root2 := Elkies28.K28R084.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16916, by decide⟩ ⟨16917, by decide⟩ ⟨16918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136473) = [(16916, 2), (16917, 2), (16918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum099 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum100 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum101 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum099 (mem084 Elkies28.K28R084.datum099 hm0) ⟨16916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum100 (mem084 Elkies28.K28R084.datum100 hm1) ⟨16917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum101 (mem084 Elkies28.K28R084.datum101 hm2) ⟨16918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136473

namespace Row136474
local instance : Fact (Nat.Prime 186187) := ⟨Elkies28.K28R084.datum107.prime⟩
noncomputable def split : SplitData 186187 where
  t0 := Elkies28.K28R084.datum107.translatedRoot
  t1 := Elkies28.K28R084.datum108.translatedRoot
  t2 := Elkies28.K28R084.datum109.translatedRoot
  exponent := Elkies28.K28R084.datum107.exponent
  root0 := Elkies28.K28R084.datum107.root
  root1 := Elkies28.K28R084.datum108.root
  root2 := Elkies28.K28R084.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16924, by decide⟩ ⟨16925, by decide⟩ ⟨16926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136474) = [(16924, 2), (16925, 2), (16926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum107 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum108 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum109 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum107 (mem084 Elkies28.K28R084.datum107 hm0) ⟨16924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum108 (mem084 Elkies28.K28R084.datum108 hm1) ⟨16925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum109 (mem084 Elkies28.K28R084.datum109 hm2) ⟨16926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136474

namespace Row136475
local instance : Fact (Nat.Prime 186191) := ⟨Elkies28.K28R084.datum110.prime⟩
noncomputable def split : SplitData 186191 where
  t0 := Elkies28.K28R084.datum110.translatedRoot
  t1 := Elkies28.K28R084.datum111.translatedRoot
  t2 := Elkies28.K28R084.datum112.translatedRoot
  exponent := Elkies28.K28R084.datum110.exponent
  root0 := Elkies28.K28R084.datum110.root
  root1 := Elkies28.K28R084.datum111.root
  root2 := Elkies28.K28R084.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16927, by decide⟩ ⟨16928, by decide⟩ ⟨16929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136475) = [(16927, 2), (16928, 2), (16929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum110 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum111 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum112 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum110 (mem084 Elkies28.K28R084.datum110 hm0) ⟨16927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum111 (mem084 Elkies28.K28R084.datum111 hm1) ⟨16928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum112 (mem084 Elkies28.K28R084.datum112 hm2) ⟨16929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136475

namespace Row136476
local instance : Fact (Nat.Prime 186229) := ⟨Elkies28.K28R084.datum113.prime⟩
noncomputable def split : SplitData 186229 where
  t0 := Elkies28.K28R084.datum113.translatedRoot
  t1 := Elkies28.K28R084.datum114.translatedRoot
  t2 := Elkies28.K28R084.datum115.translatedRoot
  exponent := Elkies28.K28R084.datum113.exponent
  root0 := Elkies28.K28R084.datum113.root
  root1 := Elkies28.K28R084.datum114.root
  root2 := Elkies28.K28R084.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16930, by decide⟩ ⟨16931, by decide⟩ ⟨16932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136476) = [(16930, 2), (16931, 2), (16932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum113 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum114 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum115 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum113 (mem084 Elkies28.K28R084.datum113 hm0) ⟨16930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum114 (mem084 Elkies28.K28R084.datum114 hm1) ⟨16931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum115 (mem084 Elkies28.K28R084.datum115 hm2) ⟨16932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136476

namespace Row136477
local instance : Fact (Nat.Prime 186343) := ⟨Elkies28.K28R084.datum124.prime⟩
noncomputable def split : SplitData 186343 where
  t0 := Elkies28.K28R084.datum124.translatedRoot
  t1 := Elkies28.K28R084.datum125.translatedRoot
  t2 := Elkies28.K28R084.datum126.translatedRoot
  exponent := Elkies28.K28R084.datum124.exponent
  root0 := Elkies28.K28R084.datum124.root
  root1 := Elkies28.K28R084.datum125.root
  root2 := Elkies28.K28R084.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16941, by decide⟩ ⟨16942, by decide⟩ ⟨16943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136477) = [(16941, 2), (16942, 2), (16943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum124 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum125 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum126 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum124 (mem084 Elkies28.K28R084.datum124 hm0) ⟨16941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum125 (mem084 Elkies28.K28R084.datum125 hm1) ⟨16942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum126 (mem084 Elkies28.K28R084.datum126 hm2) ⟨16943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136477

namespace Row136478
local instance : Fact (Nat.Prime 186551) := ⟨Elkies28.K28R084.datum132.prime⟩
noncomputable def split : SplitData 186551 where
  t0 := Elkies28.K28R084.datum132.translatedRoot
  t1 := Elkies28.K28R084.datum133.translatedRoot
  t2 := Elkies28.K28R084.datum134.translatedRoot
  exponent := Elkies28.K28R084.datum132.exponent
  root0 := Elkies28.K28R084.datum132.root
  root1 := Elkies28.K28R084.datum133.root
  root2 := Elkies28.K28R084.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16949, by decide⟩ ⟨16950, by decide⟩ ⟨16951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136478) = [(16949, 2), (16950, 2), (16951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum132 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum133 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum134 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum132 (mem084 Elkies28.K28R084.datum132 hm0) ⟨16949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum133 (mem084 Elkies28.K28R084.datum133 hm1) ⟨16950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum134 (mem084 Elkies28.K28R084.datum134 hm2) ⟨16951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136478

namespace Row136479
local instance : Fact (Nat.Prime 186583) := ⟨Elkies28.K28R084.datum137.prime⟩
noncomputable def split : SplitData 186583 where
  t0 := Elkies28.K28R084.datum137.translatedRoot
  t1 := Elkies28.K28R084.datum138.translatedRoot
  t2 := Elkies28.K28R084.datum139.translatedRoot
  exponent := Elkies28.K28R084.datum137.exponent
  root0 := Elkies28.K28R084.datum137.root
  root1 := Elkies28.K28R084.datum138.root
  root2 := Elkies28.K28R084.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16954, by decide⟩ ⟨16955, by decide⟩ ⟨16956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136479) = [(16954, 2), (16955, 2), (16956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum137 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum138 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum139 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum137 (mem084 Elkies28.K28R084.datum137 hm0) ⟨16954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum138 (mem084 Elkies28.K28R084.datum138 hm1) ⟨16955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum139 (mem084 Elkies28.K28R084.datum139 hm2) ⟨16956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136479

namespace Row136480
local instance : Fact (Nat.Prime 186733) := ⟨Elkies28.K28R084.datum150.prime⟩
noncomputable def split : SplitData 186733 where
  t0 := Elkies28.K28R084.datum150.translatedRoot
  t1 := Elkies28.K28R084.datum151.translatedRoot
  t2 := Elkies28.K28R084.datum152.translatedRoot
  exponent := Elkies28.K28R084.datum150.exponent
  root0 := Elkies28.K28R084.datum150.root
  root1 := Elkies28.K28R084.datum151.root
  root2 := Elkies28.K28R084.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16967, by decide⟩ ⟨16968, by decide⟩ ⟨16969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136480) = [(16967, 2), (16968, 2), (16969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum150 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum151 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum152 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum150 (mem084 Elkies28.K28R084.datum150 hm0) ⟨16967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum151 (mem084 Elkies28.K28R084.datum151 hm1) ⟨16968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum152 (mem084 Elkies28.K28R084.datum152 hm2) ⟨16969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136480

namespace Row136481
local instance : Fact (Nat.Prime 186763) := ⟨Elkies28.K28R084.datum155.prime⟩
noncomputable def split : SplitData 186763 where
  t0 := Elkies28.K28R084.datum155.translatedRoot
  t1 := Elkies28.K28R084.datum156.translatedRoot
  t2 := Elkies28.K28R084.datum157.translatedRoot
  exponent := Elkies28.K28R084.datum155.exponent
  root0 := Elkies28.K28R084.datum155.root
  root1 := Elkies28.K28R084.datum156.root
  root2 := Elkies28.K28R084.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16972, by decide⟩ ⟨16973, by decide⟩ ⟨16974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136481) = [(16972, 2), (16973, 2), (16974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum155 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum156 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum157 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum155 (mem084 Elkies28.K28R084.datum155 hm0) ⟨16972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum156 (mem084 Elkies28.K28R084.datum156 hm1) ⟨16973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum157 (mem084 Elkies28.K28R084.datum157 hm2) ⟨16974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136481

namespace Row136482
local instance : Fact (Nat.Prime 186877) := ⟨Elkies28.K28R084.datum162.prime⟩
noncomputable def split : SplitData 186877 where
  t0 := Elkies28.K28R084.datum162.translatedRoot
  t1 := Elkies28.K28R084.datum163.translatedRoot
  t2 := Elkies28.K28R084.datum164.translatedRoot
  exponent := Elkies28.K28R084.datum162.exponent
  root0 := Elkies28.K28R084.datum162.root
  root1 := Elkies28.K28R084.datum163.root
  root2 := Elkies28.K28R084.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16979, by decide⟩ ⟨16980, by decide⟩ ⟨16981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136482) = [(16979, 2), (16980, 2), (16981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum162 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum163 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum164 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum162 (mem084 Elkies28.K28R084.datum162 hm0) ⟨16979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum163 (mem084 Elkies28.K28R084.datum163 hm1) ⟨16980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum164 (mem084 Elkies28.K28R084.datum164 hm2) ⟨16981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136482

namespace Row136483
local instance : Fact (Nat.Prime 186883) := ⟨Elkies28.K28R084.datum165.prime⟩
noncomputable def split : SplitData 186883 where
  t0 := Elkies28.K28R084.datum165.translatedRoot
  t1 := Elkies28.K28R084.datum166.translatedRoot
  t2 := Elkies28.K28R084.datum167.translatedRoot
  exponent := Elkies28.K28R084.datum165.exponent
  root0 := Elkies28.K28R084.datum165.root
  root1 := Elkies28.K28R084.datum166.root
  root2 := Elkies28.K28R084.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16982, by decide⟩ ⟨16983, by decide⟩ ⟨16984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136483) = [(16982, 2), (16983, 2), (16984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum165 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum166 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum167 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum165 (mem084 Elkies28.K28R084.datum165 hm0) ⟨16982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum166 (mem084 Elkies28.K28R084.datum166 hm1) ⟨16983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum167 (mem084 Elkies28.K28R084.datum167 hm2) ⟨16984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136483

namespace Row136484
local instance : Fact (Nat.Prime 186959) := ⟨Elkies28.K28R084.datum170.prime⟩
noncomputable def split : SplitData 186959 where
  t0 := Elkies28.K28R084.datum170.translatedRoot
  t1 := Elkies28.K28R084.datum171.translatedRoot
  t2 := Elkies28.K28R084.datum172.translatedRoot
  exponent := Elkies28.K28R084.datum170.exponent
  root0 := Elkies28.K28R084.datum170.root
  root1 := Elkies28.K28R084.datum171.root
  root2 := Elkies28.K28R084.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16987, by decide⟩ ⟨16988, by decide⟩ ⟨16989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136484) = [(16987, 2), (16988, 2), (16989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum170 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum171 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum172 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum170 (mem084 Elkies28.K28R084.datum170 hm0) ⟨16987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum171 (mem084 Elkies28.K28R084.datum171 hm1) ⟨16988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum172 (mem084 Elkies28.K28R084.datum172 hm2) ⟨16989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136484

namespace Row136485
local instance : Fact (Nat.Prime 187111) := ⟨Elkies28.K28R084.datum176.prime⟩
noncomputable def split : SplitData 187111 where
  t0 := Elkies28.K28R084.datum176.translatedRoot
  t1 := Elkies28.K28R084.datum177.translatedRoot
  t2 := Elkies28.K28R084.datum178.translatedRoot
  exponent := Elkies28.K28R084.datum176.exponent
  root0 := Elkies28.K28R084.datum176.root
  root1 := Elkies28.K28R084.datum177.root
  root2 := Elkies28.K28R084.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨16993, by decide⟩ ⟨16994, by decide⟩ ⟨16995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136485) = [(16993, 2), (16994, 2), (16995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum176 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum177 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum178 ∈ Elkies28.K28C084.rawData := by simp [Elkies28.K28C084.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum176 (mem084 Elkies28.K28R084.datum176 hm0) ⟨16993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum177 (mem084 Elkies28.K28R084.datum177 hm1) ⟨16994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum178 (mem084 Elkies28.K28R084.datum178 hm2) ⟨16995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136485

namespace Row136486
local instance : Fact (Nat.Prime 187163) := ⟨Elkies28.K28R084.datum185.prime⟩
noncomputable def split : SplitData 187163 where
  t0 := Elkies28.K28R084.datum185.translatedRoot
  t1 := Elkies28.K28R084.datum186.translatedRoot
  t2 := Elkies28.K28R084.datum187.translatedRoot
  exponent := Elkies28.K28R084.datum185.exponent
  root0 := Elkies28.K28R084.datum185.root
  root1 := Elkies28.K28R084.datum186.root
  root2 := Elkies28.K28R084.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17002, by decide⟩ ⟨17003, by decide⟩ ⟨17004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136486) = [(17002, 2), (17003, 2), (17004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum185 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum186 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum187 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum185 (mem085 Elkies28.K28R084.datum185 hm0) ⟨17002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum186 (mem085 Elkies28.K28R084.datum186 hm1) ⟨17003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum187 (mem085 Elkies28.K28R084.datum187 hm2) ⟨17004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136486

namespace Row136487
local instance : Fact (Nat.Prime 187193) := ⟨Elkies28.K28R084.datum190.prime⟩
noncomputable def split : SplitData 187193 where
  t0 := Elkies28.K28R084.datum190.translatedRoot
  t1 := Elkies28.K28R084.datum191.translatedRoot
  t2 := Elkies28.K28R084.datum192.translatedRoot
  exponent := Elkies28.K28R084.datum190.exponent
  root0 := Elkies28.K28R084.datum190.root
  root1 := Elkies28.K28R084.datum191.root
  root2 := Elkies28.K28R084.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17007, by decide⟩ ⟨17008, by decide⟩ ⟨17009, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136487) = [(17007, 2), (17008, 2), (17009, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum190 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum191 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum192 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum190 (mem085 Elkies28.K28R084.datum190 hm0) ⟨17007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum191 (mem085 Elkies28.K28R084.datum191 hm1) ⟨17008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum192 (mem085 Elkies28.K28R084.datum192 hm2) ⟨17009, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136487

namespace Row136488
local instance : Fact (Nat.Prime 187277) := ⟨Elkies28.K28R084.datum196.prime⟩
noncomputable def split : SplitData 187277 where
  t0 := Elkies28.K28R084.datum196.translatedRoot
  t1 := Elkies28.K28R084.datum197.translatedRoot
  t2 := Elkies28.K28R084.datum198.translatedRoot
  exponent := Elkies28.K28R084.datum196.exponent
  root0 := Elkies28.K28R084.datum196.root
  root1 := Elkies28.K28R084.datum197.root
  root2 := Elkies28.K28R084.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17013, by decide⟩ ⟨17014, by decide⟩ ⟨17015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136488) = [(17013, 2), (17014, 2), (17015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum196 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum197 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum198 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R084.datum196 (mem085 Elkies28.K28R084.datum196 hm0) ⟨17013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum197 (mem085 Elkies28.K28R084.datum197 hm1) ⟨17014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R084.datum198 (mem085 Elkies28.K28R084.datum198 hm2) ⟨17015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136488

namespace Row136489
local instance : Fact (Nat.Prime 187393) := ⟨Elkies28.K28R085.datum005.prime⟩
noncomputable def split : SplitData 187393 where
  t0 := Elkies28.K28R085.datum005.translatedRoot
  t1 := Elkies28.K28R085.datum006.translatedRoot
  t2 := Elkies28.K28R085.datum007.translatedRoot
  exponent := Elkies28.K28R085.datum005.exponent
  root0 := Elkies28.K28R085.datum005.root
  root1 := Elkies28.K28R085.datum006.root
  root2 := Elkies28.K28R085.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17022, by decide⟩ ⟨17023, by decide⟩ ⟨17024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136489) = [(17022, 2), (17023, 2), (17024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum005 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum006 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum007 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum005 (mem085 Elkies28.K28R085.datum005 hm0) ⟨17022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum006 (mem085 Elkies28.K28R085.datum006 hm1) ⟨17023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum007 (mem085 Elkies28.K28R085.datum007 hm2) ⟨17024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136489

namespace Row136490
local instance : Fact (Nat.Prime 187441) := ⟨Elkies28.K28R085.datum010.prime⟩
noncomputable def split : SplitData 187441 where
  t0 := Elkies28.K28R085.datum010.translatedRoot
  t1 := Elkies28.K28R085.datum011.translatedRoot
  t2 := Elkies28.K28R085.datum012.translatedRoot
  exponent := Elkies28.K28R085.datum010.exponent
  root0 := Elkies28.K28R085.datum010.root
  root1 := Elkies28.K28R085.datum011.root
  root2 := Elkies28.K28R085.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17027, by decide⟩ ⟨17028, by decide⟩ ⟨17029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136490) = [(17027, 2), (17028, 2), (17029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum010 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum011 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum012 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum010 (mem085 Elkies28.K28R085.datum010 hm0) ⟨17027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum011 (mem085 Elkies28.K28R085.datum011 hm1) ⟨17028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum012 (mem085 Elkies28.K28R085.datum012 hm2) ⟨17029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136490

namespace Row136491
local instance : Fact (Nat.Prime 187477) := ⟨Elkies28.K28R085.datum015.prime⟩
noncomputable def split : SplitData 187477 where
  t0 := Elkies28.K28R085.datum015.translatedRoot
  t1 := Elkies28.K28R085.datum016.translatedRoot
  t2 := Elkies28.K28R085.datum017.translatedRoot
  exponent := Elkies28.K28R085.datum015.exponent
  root0 := Elkies28.K28R085.datum015.root
  root1 := Elkies28.K28R085.datum016.root
  root2 := Elkies28.K28R085.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17032, by decide⟩ ⟨17033, by decide⟩ ⟨17034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136491) = [(17032, 2), (17033, 2), (17034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum015 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum016 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum017 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum015 (mem085 Elkies28.K28R085.datum015 hm0) ⟨17032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum016 (mem085 Elkies28.K28R085.datum016 hm1) ⟨17033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum017 (mem085 Elkies28.K28R085.datum017 hm2) ⟨17034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136491

namespace Row136492
local instance : Fact (Nat.Prime 187639) := ⟨Elkies28.K28R085.datum025.prime⟩
noncomputable def split : SplitData 187639 where
  t0 := Elkies28.K28R085.datum025.translatedRoot
  t1 := Elkies28.K28R085.datum026.translatedRoot
  t2 := Elkies28.K28R085.datum027.translatedRoot
  exponent := Elkies28.K28R085.datum025.exponent
  root0 := Elkies28.K28R085.datum025.root
  root1 := Elkies28.K28R085.datum026.root
  root2 := Elkies28.K28R085.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17042, by decide⟩ ⟨17043, by decide⟩ ⟨17044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136492) = [(17042, 2), (17043, 2), (17044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum025 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum026 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum027 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum025 (mem085 Elkies28.K28R085.datum025 hm0) ⟨17042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum026 (mem085 Elkies28.K28R085.datum026 hm1) ⟨17043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum027 (mem085 Elkies28.K28R085.datum027 hm2) ⟨17044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136492

namespace Row136493
local instance : Fact (Nat.Prime 187699) := ⟨Elkies28.K28R085.datum030.prime⟩
noncomputable def split : SplitData 187699 where
  t0 := Elkies28.K28R085.datum030.translatedRoot
  t1 := Elkies28.K28R085.datum031.translatedRoot
  t2 := Elkies28.K28R085.datum032.translatedRoot
  exponent := Elkies28.K28R085.datum030.exponent
  root0 := Elkies28.K28R085.datum030.root
  root1 := Elkies28.K28R085.datum031.root
  root2 := Elkies28.K28R085.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17047, by decide⟩ ⟨17048, by decide⟩ ⟨17049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136493) = [(17047, 2), (17048, 2), (17049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum030 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum031 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum032 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum030 (mem085 Elkies28.K28R085.datum030 hm0) ⟨17047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum031 (mem085 Elkies28.K28R085.datum031 hm1) ⟨17048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum032 (mem085 Elkies28.K28R085.datum032 hm2) ⟨17049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136493

namespace Row136494
local instance : Fact (Nat.Prime 187763) := ⟨Elkies28.K28R085.datum035.prime⟩
noncomputable def split : SplitData 187763 where
  t0 := Elkies28.K28R085.datum035.translatedRoot
  t1 := Elkies28.K28R085.datum036.translatedRoot
  t2 := Elkies28.K28R085.datum037.translatedRoot
  exponent := Elkies28.K28R085.datum035.exponent
  root0 := Elkies28.K28R085.datum035.root
  root1 := Elkies28.K28R085.datum036.root
  root2 := Elkies28.K28R085.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17052, by decide⟩ ⟨17053, by decide⟩ ⟨17054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136494) = [(17052, 2), (17053, 2), (17054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum035 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum036 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum037 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum035 (mem085 Elkies28.K28R085.datum035 hm0) ⟨17052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum036 (mem085 Elkies28.K28R085.datum036 hm1) ⟨17053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum037 (mem085 Elkies28.K28R085.datum037 hm2) ⟨17054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136494

namespace Row136495
local instance : Fact (Nat.Prime 187793) := ⟨Elkies28.K28R085.datum039.prime⟩
noncomputable def split : SplitData 187793 where
  t0 := Elkies28.K28R085.datum039.translatedRoot
  t1 := Elkies28.K28R085.datum040.translatedRoot
  t2 := Elkies28.K28R085.datum041.translatedRoot
  exponent := Elkies28.K28R085.datum039.exponent
  root0 := Elkies28.K28R085.datum039.root
  root1 := Elkies28.K28R085.datum040.root
  root2 := Elkies28.K28R085.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17056, by decide⟩ ⟨17057, by decide⟩ ⟨17058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136495) = [(17056, 2), (17057, 2), (17058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum039 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum040 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum041 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum039 (mem085 Elkies28.K28R085.datum039 hm0) ⟨17056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum040 (mem085 Elkies28.K28R085.datum040 hm1) ⟨17057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum041 (mem085 Elkies28.K28R085.datum041 hm2) ⟨17058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136495

namespace Row136496
local instance : Fact (Nat.Prime 187951) := ⟨Elkies28.K28R085.datum048.prime⟩
noncomputable def split : SplitData 187951 where
  t0 := Elkies28.K28R085.datum048.translatedRoot
  t1 := Elkies28.K28R085.datum049.translatedRoot
  t2 := Elkies28.K28R085.datum050.translatedRoot
  exponent := Elkies28.K28R085.datum048.exponent
  root0 := Elkies28.K28R085.datum048.root
  root1 := Elkies28.K28R085.datum049.root
  root2 := Elkies28.K28R085.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17065, by decide⟩ ⟨17066, by decide⟩ ⟨17067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136496) = [(17065, 2), (17066, 2), (17067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum048 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum049 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum050 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum048 (mem085 Elkies28.K28R085.datum048 hm0) ⟨17065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum049 (mem085 Elkies28.K28R085.datum049 hm1) ⟨17066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum050 (mem085 Elkies28.K28R085.datum050 hm2) ⟨17067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136496

namespace Row136497
local instance : Fact (Nat.Prime 188021) := ⟨Elkies28.K28R085.datum055.prime⟩
noncomputable def split : SplitData 188021 where
  t0 := Elkies28.K28R085.datum055.translatedRoot
  t1 := Elkies28.K28R085.datum056.translatedRoot
  t2 := Elkies28.K28R085.datum057.translatedRoot
  exponent := Elkies28.K28R085.datum055.exponent
  root0 := Elkies28.K28R085.datum055.root
  root1 := Elkies28.K28R085.datum056.root
  root2 := Elkies28.K28R085.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17072, by decide⟩ ⟨17073, by decide⟩ ⟨17074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136497) = [(17072, 2), (17073, 2), (17074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum055 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum056 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum057 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum055 (mem085 Elkies28.K28R085.datum055 hm0) ⟨17072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum056 (mem085 Elkies28.K28R085.datum056 hm1) ⟨17073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum057 (mem085 Elkies28.K28R085.datum057 hm2) ⟨17074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136497

namespace Row136498
local instance : Fact (Nat.Prime 188029) := ⟨Elkies28.K28R085.datum058.prime⟩
noncomputable def split : SplitData 188029 where
  t0 := Elkies28.K28R085.datum058.translatedRoot
  t1 := Elkies28.K28R085.datum059.translatedRoot
  t2 := Elkies28.K28R085.datum060.translatedRoot
  exponent := Elkies28.K28R085.datum058.exponent
  root0 := Elkies28.K28R085.datum058.root
  root1 := Elkies28.K28R085.datum059.root
  root2 := Elkies28.K28R085.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17075, by decide⟩ ⟨17076, by decide⟩ ⟨17077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136498) = [(17075, 2), (17076, 2), (17077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum058 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum059 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum060 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum058 (mem085 Elkies28.K28R085.datum058 hm0) ⟨17075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum059 (mem085 Elkies28.K28R085.datum059 hm1) ⟨17076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum060 (mem085 Elkies28.K28R085.datum060 hm2) ⟨17077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136498

namespace Row136499
local instance : Fact (Nat.Prime 188143) := ⟨Elkies28.K28R085.datum062.prime⟩
noncomputable def split : SplitData 188143 where
  t0 := Elkies28.K28R085.datum062.translatedRoot
  t1 := Elkies28.K28R085.datum063.translatedRoot
  t2 := Elkies28.K28R085.datum064.translatedRoot
  exponent := Elkies28.K28R085.datum062.exponent
  root0 := Elkies28.K28R085.datum062.root
  root1 := Elkies28.K28R085.datum063.root
  root2 := Elkies28.K28R085.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17079, by decide⟩ ⟨17080, by decide⟩ ⟨17081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136499) = [(17079, 2), (17080, 2), (17081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum062 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum063 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum064 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum062 (mem085 Elkies28.K28R085.datum062 hm0) ⟨17079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum063 (mem085 Elkies28.K28R085.datum063 hm1) ⟨17080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum064 (mem085 Elkies28.K28R085.datum064 hm2) ⟨17081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136499

namespace Row136500
local instance : Fact (Nat.Prime 188147) := ⟨Elkies28.K28R085.datum065.prime⟩
noncomputable def split : SplitData 188147 where
  t0 := Elkies28.K28R085.datum065.translatedRoot
  t1 := Elkies28.K28R085.datum066.translatedRoot
  t2 := Elkies28.K28R085.datum067.translatedRoot
  exponent := Elkies28.K28R085.datum065.exponent
  root0 := Elkies28.K28R085.datum065.root
  root1 := Elkies28.K28R085.datum066.root
  root2 := Elkies28.K28R085.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17082, by decide⟩ ⟨17083, by decide⟩ ⟨17084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136500) = [(17082, 2), (17083, 2), (17084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum065 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum066 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum067 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum065 (mem085 Elkies28.K28R085.datum065 hm0) ⟨17082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum066 (mem085 Elkies28.K28R085.datum066 hm1) ⟨17083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum067 (mem085 Elkies28.K28R085.datum067 hm2) ⟨17084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136500

namespace Row136501
local instance : Fact (Nat.Prime 188179) := ⟨Elkies28.K28R085.datum068.prime⟩
noncomputable def split : SplitData 188179 where
  t0 := Elkies28.K28R085.datum068.translatedRoot
  t1 := Elkies28.K28R085.datum069.translatedRoot
  t2 := Elkies28.K28R085.datum070.translatedRoot
  exponent := Elkies28.K28R085.datum068.exponent
  root0 := Elkies28.K28R085.datum068.root
  root1 := Elkies28.K28R085.datum069.root
  root2 := Elkies28.K28R085.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17085, by decide⟩ ⟨17086, by decide⟩ ⟨17087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136501) = [(17085, 2), (17086, 2), (17087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum068 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum069 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum070 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum068 (mem085 Elkies28.K28R085.datum068 hm0) ⟨17085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum069 (mem085 Elkies28.K28R085.datum069 hm1) ⟨17086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum070 (mem085 Elkies28.K28R085.datum070 hm2) ⟨17087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136501

namespace Row136502
local instance : Fact (Nat.Prime 188189) := ⟨Elkies28.K28R085.datum071.prime⟩
noncomputable def split : SplitData 188189 where
  t0 := Elkies28.K28R085.datum071.translatedRoot
  t1 := Elkies28.K28R085.datum072.translatedRoot
  t2 := Elkies28.K28R085.datum073.translatedRoot
  exponent := Elkies28.K28R085.datum071.exponent
  root0 := Elkies28.K28R085.datum071.root
  root1 := Elkies28.K28R085.datum072.root
  root2 := Elkies28.K28R085.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17088, by decide⟩ ⟨17089, by decide⟩ ⟨17090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136502) = [(17088, 2), (17089, 2), (17090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum071 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum072 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum073 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum071 (mem085 Elkies28.K28R085.datum071 hm0) ⟨17088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum072 (mem085 Elkies28.K28R085.datum072 hm1) ⟨17089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum073 (mem085 Elkies28.K28R085.datum073 hm2) ⟨17090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136502

namespace Row136503
local instance : Fact (Nat.Prime 188197) := ⟨Elkies28.K28R085.datum074.prime⟩
noncomputable def split : SplitData 188197 where
  t0 := Elkies28.K28R085.datum074.translatedRoot
  t1 := Elkies28.K28R085.datum075.translatedRoot
  t2 := Elkies28.K28R085.datum076.translatedRoot
  exponent := Elkies28.K28R085.datum074.exponent
  root0 := Elkies28.K28R085.datum074.root
  root1 := Elkies28.K28R085.datum075.root
  root2 := Elkies28.K28R085.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17091, by decide⟩ ⟨17092, by decide⟩ ⟨17093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136503) = [(17091, 2), (17092, 2), (17093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum074 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum075 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum076 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum074 (mem085 Elkies28.K28R085.datum074 hm0) ⟨17091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum075 (mem085 Elkies28.K28R085.datum075 hm1) ⟨17092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum076 (mem085 Elkies28.K28R085.datum076 hm2) ⟨17093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136503

namespace Row136504
local instance : Fact (Nat.Prime 188323) := ⟨Elkies28.K28R085.datum079.prime⟩
noncomputable def split : SplitData 188323 where
  t0 := Elkies28.K28R085.datum079.translatedRoot
  t1 := Elkies28.K28R085.datum080.translatedRoot
  t2 := Elkies28.K28R085.datum081.translatedRoot
  exponent := Elkies28.K28R085.datum079.exponent
  root0 := Elkies28.K28R085.datum079.root
  root1 := Elkies28.K28R085.datum080.root
  root2 := Elkies28.K28R085.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17096, by decide⟩ ⟨17097, by decide⟩ ⟨17098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136504) = [(17096, 2), (17097, 2), (17098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum079 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum080 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum081 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum079 (mem085 Elkies28.K28R085.datum079 hm0) ⟨17096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum080 (mem085 Elkies28.K28R085.datum080 hm1) ⟨17097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum081 (mem085 Elkies28.K28R085.datum081 hm2) ⟨17098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136504

namespace Row136505
local instance : Fact (Nat.Prime 188333) := ⟨Elkies28.K28R085.datum082.prime⟩
noncomputable def split : SplitData 188333 where
  t0 := Elkies28.K28R085.datum082.translatedRoot
  t1 := Elkies28.K28R085.datum083.translatedRoot
  t2 := Elkies28.K28R085.datum084.translatedRoot
  exponent := Elkies28.K28R085.datum082.exponent
  root0 := Elkies28.K28R085.datum082.root
  root1 := Elkies28.K28R085.datum083.root
  root2 := Elkies28.K28R085.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17099, by decide⟩ ⟨17100, by decide⟩ ⟨17101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136505) = [(17099, 2), (17100, 2), (17101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum082 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum083 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum084 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum082 (mem085 Elkies28.K28R085.datum082 hm0) ⟨17099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum083 (mem085 Elkies28.K28R085.datum083 hm1) ⟨17100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum084 (mem085 Elkies28.K28R085.datum084 hm2) ⟨17101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136505

namespace Row136506
local instance : Fact (Nat.Prime 188483) := ⟨Elkies28.K28R085.datum093.prime⟩
noncomputable def split : SplitData 188483 where
  t0 := Elkies28.K28R085.datum093.translatedRoot
  t1 := Elkies28.K28R085.datum094.translatedRoot
  t2 := Elkies28.K28R085.datum095.translatedRoot
  exponent := Elkies28.K28R085.datum093.exponent
  root0 := Elkies28.K28R085.datum093.root
  root1 := Elkies28.K28R085.datum094.root
  root2 := Elkies28.K28R085.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17110, by decide⟩ ⟨17111, by decide⟩ ⟨17112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136506) = [(17110, 2), (17111, 2), (17112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum093 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum094 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum095 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum093 (mem085 Elkies28.K28R085.datum093 hm0) ⟨17110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum094 (mem085 Elkies28.K28R085.datum094 hm1) ⟨17111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum095 (mem085 Elkies28.K28R085.datum095 hm2) ⟨17112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136506

namespace Row136507
local instance : Fact (Nat.Prime 188527) := ⟨Elkies28.K28R085.datum097.prime⟩
noncomputable def split : SplitData 188527 where
  t0 := Elkies28.K28R085.datum097.translatedRoot
  t1 := Elkies28.K28R085.datum098.translatedRoot
  t2 := Elkies28.K28R085.datum099.translatedRoot
  exponent := Elkies28.K28R085.datum097.exponent
  root0 := Elkies28.K28R085.datum097.root
  root1 := Elkies28.K28R085.datum098.root
  root2 := Elkies28.K28R085.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17114, by decide⟩ ⟨17115, by decide⟩ ⟨17116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136507) = [(17114, 2), (17115, 2), (17116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum097 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum098 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum099 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum097 (mem085 Elkies28.K28R085.datum097 hm0) ⟨17114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum098 (mem085 Elkies28.K28R085.datum098 hm1) ⟨17115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum099 (mem085 Elkies28.K28R085.datum099 hm2) ⟨17116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136507

namespace Row136508
local instance : Fact (Nat.Prime 188563) := ⟨Elkies28.K28R085.datum100.prime⟩
noncomputable def split : SplitData 188563 where
  t0 := Elkies28.K28R085.datum100.translatedRoot
  t1 := Elkies28.K28R085.datum101.translatedRoot
  t2 := Elkies28.K28R085.datum102.translatedRoot
  exponent := Elkies28.K28R085.datum100.exponent
  root0 := Elkies28.K28R085.datum100.root
  root1 := Elkies28.K28R085.datum101.root
  root2 := Elkies28.K28R085.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17117, by decide⟩ ⟨17118, by decide⟩ ⟨17119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136508) = [(17117, 2), (17118, 2), (17119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum100 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum101 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum102 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum100 (mem085 Elkies28.K28R085.datum100 hm0) ⟨17117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum101 (mem085 Elkies28.K28R085.datum101 hm1) ⟨17118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum102 (mem085 Elkies28.K28R085.datum102 hm2) ⟨17119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136508

namespace Row136509
local instance : Fact (Nat.Prime 188633) := ⟨Elkies28.K28R085.datum104.prime⟩
noncomputable def split : SplitData 188633 where
  t0 := Elkies28.K28R085.datum104.translatedRoot
  t1 := Elkies28.K28R085.datum105.translatedRoot
  t2 := Elkies28.K28R085.datum106.translatedRoot
  exponent := Elkies28.K28R085.datum104.exponent
  root0 := Elkies28.K28R085.datum104.root
  root1 := Elkies28.K28R085.datum105.root
  root2 := Elkies28.K28R085.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17121, by decide⟩ ⟨17122, by decide⟩ ⟨17123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136509) = [(17121, 2), (17122, 2), (17123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum104 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum105 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum106 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum104 (mem085 Elkies28.K28R085.datum104 hm0) ⟨17121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum105 (mem085 Elkies28.K28R085.datum105 hm1) ⟨17122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum106 (mem085 Elkies28.K28R085.datum106 hm2) ⟨17123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136509

namespace Row136510
local instance : Fact (Nat.Prime 188653) := ⟨Elkies28.K28R085.datum107.prime⟩
noncomputable def split : SplitData 188653 where
  t0 := Elkies28.K28R085.datum107.translatedRoot
  t1 := Elkies28.K28R085.datum108.translatedRoot
  t2 := Elkies28.K28R085.datum109.translatedRoot
  exponent := Elkies28.K28R085.datum107.exponent
  root0 := Elkies28.K28R085.datum107.root
  root1 := Elkies28.K28R085.datum108.root
  root2 := Elkies28.K28R085.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17124, by decide⟩ ⟨17125, by decide⟩ ⟨17126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136510) = [(17124, 2), (17125, 2), (17126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum107 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum108 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum109 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum107 (mem085 Elkies28.K28R085.datum107 hm0) ⟨17124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum108 (mem085 Elkies28.K28R085.datum108 hm1) ⟨17125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum109 (mem085 Elkies28.K28R085.datum109 hm2) ⟨17126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136510

namespace Row136511
local instance : Fact (Nat.Prime 188693) := ⟨Elkies28.K28R085.datum111.prime⟩
noncomputable def split : SplitData 188693 where
  t0 := Elkies28.K28R085.datum111.translatedRoot
  t1 := Elkies28.K28R085.datum112.translatedRoot
  t2 := Elkies28.K28R085.datum113.translatedRoot
  exponent := Elkies28.K28R085.datum111.exponent
  root0 := Elkies28.K28R085.datum111.root
  root1 := Elkies28.K28R085.datum112.root
  root2 := Elkies28.K28R085.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17128, by decide⟩ ⟨17129, by decide⟩ ⟨17130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136511) = [(17128, 2), (17129, 2), (17130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum111 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum112 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum113 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum111 (mem085 Elkies28.K28R085.datum111 hm0) ⟨17128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum112 (mem085 Elkies28.K28R085.datum112 hm1) ⟨17129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum113 (mem085 Elkies28.K28R085.datum113 hm2) ⟨17130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136511

namespace Row136512
local instance : Fact (Nat.Prime 188701) := ⟨Elkies28.K28R085.datum114.prime⟩
noncomputable def split : SplitData 188701 where
  t0 := Elkies28.K28R085.datum114.translatedRoot
  t1 := Elkies28.K28R085.datum115.translatedRoot
  t2 := Elkies28.K28R085.datum116.translatedRoot
  exponent := Elkies28.K28R085.datum114.exponent
  root0 := Elkies28.K28R085.datum114.root
  root1 := Elkies28.K28R085.datum115.root
  root2 := Elkies28.K28R085.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17131, by decide⟩ ⟨17132, by decide⟩ ⟨17133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136512) = [(17131, 2), (17132, 2), (17133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum114 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum115 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum116 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum114 (mem085 Elkies28.K28R085.datum114 hm0) ⟨17131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum115 (mem085 Elkies28.K28R085.datum115 hm1) ⟨17132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum116 (mem085 Elkies28.K28R085.datum116 hm2) ⟨17133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136512

namespace Row136513
local instance : Fact (Nat.Prime 188707) := ⟨Elkies28.K28R085.datum117.prime⟩
noncomputable def split : SplitData 188707 where
  t0 := Elkies28.K28R085.datum117.translatedRoot
  t1 := Elkies28.K28R085.datum118.translatedRoot
  t2 := Elkies28.K28R085.datum119.translatedRoot
  exponent := Elkies28.K28R085.datum117.exponent
  root0 := Elkies28.K28R085.datum117.root
  root1 := Elkies28.K28R085.datum118.root
  root2 := Elkies28.K28R085.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17134, by decide⟩ ⟨17135, by decide⟩ ⟨17136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136513) = [(17134, 2), (17135, 2), (17136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum117 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum118 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum119 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum117 (mem085 Elkies28.K28R085.datum117 hm0) ⟨17134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum118 (mem085 Elkies28.K28R085.datum118 hm1) ⟨17135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum119 (mem085 Elkies28.K28R085.datum119 hm2) ⟨17136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136513

namespace Row136514
local instance : Fact (Nat.Prime 188801) := ⟨Elkies28.K28R085.datum126.prime⟩
noncomputable def split : SplitData 188801 where
  t0 := Elkies28.K28R085.datum126.translatedRoot
  t1 := Elkies28.K28R085.datum127.translatedRoot
  t2 := Elkies28.K28R085.datum128.translatedRoot
  exponent := Elkies28.K28R085.datum126.exponent
  root0 := Elkies28.K28R085.datum126.root
  root1 := Elkies28.K28R085.datum127.root
  root2 := Elkies28.K28R085.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17143, by decide⟩ ⟨17144, by decide⟩ ⟨17145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136514) = [(17143, 2), (17144, 2), (17145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum126 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum127 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum128 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum126 (mem085 Elkies28.K28R085.datum126 hm0) ⟨17143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum127 (mem085 Elkies28.K28R085.datum127 hm1) ⟨17144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum128 (mem085 Elkies28.K28R085.datum128 hm2) ⟨17145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136514

namespace Row136515
local instance : Fact (Nat.Prime 188827) := ⟨Elkies28.K28R085.datum129.prime⟩
noncomputable def split : SplitData 188827 where
  t0 := Elkies28.K28R085.datum129.translatedRoot
  t1 := Elkies28.K28R085.datum130.translatedRoot
  t2 := Elkies28.K28R085.datum131.translatedRoot
  exponent := Elkies28.K28R085.datum129.exponent
  root0 := Elkies28.K28R085.datum129.root
  root1 := Elkies28.K28R085.datum130.root
  root2 := Elkies28.K28R085.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17146, by decide⟩ ⟨17147, by decide⟩ ⟨17148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136515) = [(17146, 2), (17147, 2), (17148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum129 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum130 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum131 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum129 (mem085 Elkies28.K28R085.datum129 hm0) ⟨17146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum130 (mem085 Elkies28.K28R085.datum130 hm1) ⟨17147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum131 (mem085 Elkies28.K28R085.datum131 hm2) ⟨17148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136515

namespace Row136516
local instance : Fact (Nat.Prime 188869) := ⟨Elkies28.K28R085.datum135.prime⟩
noncomputable def split : SplitData 188869 where
  t0 := Elkies28.K28R085.datum135.translatedRoot
  t1 := Elkies28.K28R085.datum136.translatedRoot
  t2 := Elkies28.K28R085.datum137.translatedRoot
  exponent := Elkies28.K28R085.datum135.exponent
  root0 := Elkies28.K28R085.datum135.root
  root1 := Elkies28.K28R085.datum136.root
  root2 := Elkies28.K28R085.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17152, by decide⟩ ⟨17153, by decide⟩ ⟨17154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136516) = [(17152, 2), (17153, 2), (17154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum135 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum136 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum137 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum135 (mem085 Elkies28.K28R085.datum135 hm0) ⟨17152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum136 (mem085 Elkies28.K28R085.datum136 hm1) ⟨17153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum137 (mem085 Elkies28.K28R085.datum137 hm2) ⟨17154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136516

namespace Row136517
local instance : Fact (Nat.Prime 188953) := ⟨Elkies28.K28R085.datum143.prime⟩
noncomputable def split : SplitData 188953 where
  t0 := Elkies28.K28R085.datum143.translatedRoot
  t1 := Elkies28.K28R085.datum144.translatedRoot
  t2 := Elkies28.K28R085.datum145.translatedRoot
  exponent := Elkies28.K28R085.datum143.exponent
  root0 := Elkies28.K28R085.datum143.root
  root1 := Elkies28.K28R085.datum144.root
  root2 := Elkies28.K28R085.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17160, by decide⟩ ⟨17161, by decide⟩ ⟨17162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136517) = [(17160, 2), (17161, 2), (17162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum143 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum144 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum145 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum143 (mem085 Elkies28.K28R085.datum143 hm0) ⟨17160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum144 (mem085 Elkies28.K28R085.datum144 hm1) ⟨17161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum145 (mem085 Elkies28.K28R085.datum145 hm2) ⟨17162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136517

namespace Row136518
local instance : Fact (Nat.Prime 189019) := ⟨Elkies28.K28R085.datum150.prime⟩
noncomputable def split : SplitData 189019 where
  t0 := Elkies28.K28R085.datum150.translatedRoot
  t1 := Elkies28.K28R085.datum151.translatedRoot
  t2 := Elkies28.K28R085.datum152.translatedRoot
  exponent := Elkies28.K28R085.datum150.exponent
  root0 := Elkies28.K28R085.datum150.root
  root1 := Elkies28.K28R085.datum151.root
  root2 := Elkies28.K28R085.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17167, by decide⟩ ⟨17168, by decide⟩ ⟨17169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136518) = [(17167, 2), (17168, 2), (17169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum150 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum151 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum152 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum150 (mem085 Elkies28.K28R085.datum150 hm0) ⟨17167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum151 (mem085 Elkies28.K28R085.datum151 hm1) ⟨17168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum152 (mem085 Elkies28.K28R085.datum152 hm2) ⟨17169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136518

namespace Row136519
local instance : Fact (Nat.Prime 189067) := ⟨Elkies28.K28R085.datum155.prime⟩
noncomputable def split : SplitData 189067 where
  t0 := Elkies28.K28R085.datum155.translatedRoot
  t1 := Elkies28.K28R085.datum156.translatedRoot
  t2 := Elkies28.K28R085.datum157.translatedRoot
  exponent := Elkies28.K28R085.datum155.exponent
  root0 := Elkies28.K28R085.datum155.root
  root1 := Elkies28.K28R085.datum156.root
  root2 := Elkies28.K28R085.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17172, by decide⟩ ⟨17173, by decide⟩ ⟨17174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136519) = [(17172, 2), (17173, 2), (17174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum155 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum156 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum157 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum155 (mem085 Elkies28.K28R085.datum155 hm0) ⟨17172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum156 (mem085 Elkies28.K28R085.datum156 hm1) ⟨17173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum157 (mem085 Elkies28.K28R085.datum157 hm2) ⟨17174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136519

namespace Row136520
local instance : Fact (Nat.Prime 189149) := ⟨Elkies28.K28R085.datum158.prime⟩
noncomputable def split : SplitData 189149 where
  t0 := Elkies28.K28R085.datum158.translatedRoot
  t1 := Elkies28.K28R085.datum159.translatedRoot
  t2 := Elkies28.K28R085.datum160.translatedRoot
  exponent := Elkies28.K28R085.datum158.exponent
  root0 := Elkies28.K28R085.datum158.root
  root1 := Elkies28.K28R085.datum159.root
  root2 := Elkies28.K28R085.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17175, by decide⟩ ⟨17176, by decide⟩ ⟨17177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136520) = [(17175, 2), (17176, 2), (17177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum158 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum159 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum160 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum158 (mem085 Elkies28.K28R085.datum158 hm0) ⟨17175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum159 (mem085 Elkies28.K28R085.datum159 hm1) ⟨17176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum160 (mem085 Elkies28.K28R085.datum160 hm2) ⟨17177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136520

namespace Row136521
local instance : Fact (Nat.Prime 189271) := ⟨Elkies28.K28R085.datum166.prime⟩
noncomputable def split : SplitData 189271 where
  t0 := Elkies28.K28R085.datum166.translatedRoot
  t1 := Elkies28.K28R085.datum167.translatedRoot
  t2 := Elkies28.K28R085.datum168.translatedRoot
  exponent := Elkies28.K28R085.datum166.exponent
  root0 := Elkies28.K28R085.datum166.root
  root1 := Elkies28.K28R085.datum167.root
  root2 := Elkies28.K28R085.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17183, by decide⟩ ⟨17184, by decide⟩ ⟨17185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136521) = [(17183, 2), (17184, 2), (17185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum166 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum167 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum168 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum166 (mem085 Elkies28.K28R085.datum166 hm0) ⟨17183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum167 (mem085 Elkies28.K28R085.datum167 hm1) ⟨17184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum168 (mem085 Elkies28.K28R085.datum168 hm2) ⟨17185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136521

namespace Row136522
local instance : Fact (Nat.Prime 189361) := ⟨Elkies28.K28R085.datum172.prime⟩
noncomputable def split : SplitData 189361 where
  t0 := Elkies28.K28R085.datum172.translatedRoot
  t1 := Elkies28.K28R085.datum173.translatedRoot
  t2 := Elkies28.K28R085.datum174.translatedRoot
  exponent := Elkies28.K28R085.datum172.exponent
  root0 := Elkies28.K28R085.datum172.root
  root1 := Elkies28.K28R085.datum173.root
  root2 := Elkies28.K28R085.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17189, by decide⟩ ⟨17190, by decide⟩ ⟨17191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136522) = [(17189, 2), (17190, 2), (17191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum172 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum173 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum174 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum172 (mem085 Elkies28.K28R085.datum172 hm0) ⟨17189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum173 (mem085 Elkies28.K28R085.datum173 hm1) ⟨17190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum174 (mem085 Elkies28.K28R085.datum174 hm2) ⟨17191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136522

namespace Row136523
local instance : Fact (Nat.Prime 189473) := ⟨Elkies28.K28R085.datum181.prime⟩
noncomputable def split : SplitData 189473 where
  t0 := Elkies28.K28R085.datum181.translatedRoot
  t1 := Elkies28.K28R085.datum182.translatedRoot
  t2 := Elkies28.K28R085.datum183.translatedRoot
  exponent := Elkies28.K28R085.datum181.exponent
  root0 := Elkies28.K28R085.datum181.root
  root1 := Elkies28.K28R085.datum182.root
  root2 := Elkies28.K28R085.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17198, by decide⟩ ⟨17199, by decide⟩ ⟨17200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136523) = [(17198, 2), (17199, 2), (17200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum181 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum182 ∈ Elkies28.K28C085.rawData := by simp [Elkies28.K28C085.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum183 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum181 (mem085 Elkies28.K28R085.datum181 hm0) ⟨17198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum182 (mem085 Elkies28.K28R085.datum182 hm1) ⟨17199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum183 (mem086 Elkies28.K28R085.datum183 hm2) ⟨17200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136523

namespace Row136524
local instance : Fact (Nat.Prime 189491) := ⟨Elkies28.K28R085.datum184.prime⟩
noncomputable def split : SplitData 189491 where
  t0 := Elkies28.K28R085.datum184.translatedRoot
  t1 := Elkies28.K28R085.datum185.translatedRoot
  t2 := Elkies28.K28R085.datum186.translatedRoot
  exponent := Elkies28.K28R085.datum184.exponent
  root0 := Elkies28.K28R085.datum184.root
  root1 := Elkies28.K28R085.datum185.root
  root2 := Elkies28.K28R085.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17201, by decide⟩ ⟨17202, by decide⟩ ⟨17203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136524) = [(17201, 2), (17202, 2), (17203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum184 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum185 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum186 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum184 (mem086 Elkies28.K28R085.datum184 hm0) ⟨17201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum185 (mem086 Elkies28.K28R085.datum185 hm1) ⟨17202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum186 (mem086 Elkies28.K28R085.datum186 hm2) ⟨17203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136524

namespace Row136525
local instance : Fact (Nat.Prime 189547) := ⟨Elkies28.K28R085.datum190.prime⟩
noncomputable def split : SplitData 189547 where
  t0 := Elkies28.K28R085.datum190.translatedRoot
  t1 := Elkies28.K28R085.datum191.translatedRoot
  t2 := Elkies28.K28R085.datum192.translatedRoot
  exponent := Elkies28.K28R085.datum190.exponent
  root0 := Elkies28.K28R085.datum190.root
  root1 := Elkies28.K28R085.datum191.root
  root2 := Elkies28.K28R085.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17207, by decide⟩ ⟨17208, by decide⟩ ⟨17209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136525) = [(17207, 2), (17208, 2), (17209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum190 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum191 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum192 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum190 (mem086 Elkies28.K28R085.datum190 hm0) ⟨17207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum191 (mem086 Elkies28.K28R085.datum191 hm1) ⟨17208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum192 (mem086 Elkies28.K28R085.datum192 hm2) ⟨17209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136525

namespace Row136526
local instance : Fact (Nat.Prime 189617) := ⟨Elkies28.K28R085.datum197.prime⟩
noncomputable def split : SplitData 189617 where
  t0 := Elkies28.K28R085.datum197.translatedRoot
  t1 := Elkies28.K28R085.datum198.translatedRoot
  t2 := Elkies28.K28R085.datum199.translatedRoot
  exponent := Elkies28.K28R085.datum197.exponent
  root0 := Elkies28.K28R085.datum197.root
  root1 := Elkies28.K28R085.datum198.root
  root2 := Elkies28.K28R085.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17214, by decide⟩ ⟨17215, by decide⟩ ⟨17216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136526) = [(17214, 2), (17215, 2), (17216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum197 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum198 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R085.datum199 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R085.datum197 (mem086 Elkies28.K28R085.datum197 hm0) ⟨17214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum198 (mem086 Elkies28.K28R085.datum198 hm1) ⟨17215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R085.datum199 (mem086 Elkies28.K28R085.datum199 hm2) ⟨17216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136526

namespace Row136527
local instance : Fact (Nat.Prime 189799) := ⟨Elkies28.K28R086.datum009.prime⟩
noncomputable def split : SplitData 189799 where
  t0 := Elkies28.K28R086.datum009.translatedRoot
  t1 := Elkies28.K28R086.datum010.translatedRoot
  t2 := Elkies28.K28R086.datum011.translatedRoot
  exponent := Elkies28.K28R086.datum009.exponent
  root0 := Elkies28.K28R086.datum009.root
  root1 := Elkies28.K28R086.datum010.root
  root2 := Elkies28.K28R086.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17226, by decide⟩ ⟨17227, by decide⟩ ⟨17228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136527) = [(17226, 2), (17227, 2), (17228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum009 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum010 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum011 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum009 (mem086 Elkies28.K28R086.datum009 hm0) ⟨17226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum010 (mem086 Elkies28.K28R086.datum010 hm1) ⟨17227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum011 (mem086 Elkies28.K28R086.datum011 hm2) ⟨17228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136527

namespace Row136528
local instance : Fact (Nat.Prime 189817) := ⟨Elkies28.K28R086.datum012.prime⟩
noncomputable def split : SplitData 189817 where
  t0 := Elkies28.K28R086.datum012.translatedRoot
  t1 := Elkies28.K28R086.datum013.translatedRoot
  t2 := Elkies28.K28R086.datum014.translatedRoot
  exponent := Elkies28.K28R086.datum012.exponent
  root0 := Elkies28.K28R086.datum012.root
  root1 := Elkies28.K28R086.datum013.root
  root2 := Elkies28.K28R086.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17229, by decide⟩ ⟨17230, by decide⟩ ⟨17231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136528) = [(17229, 2), (17230, 2), (17231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum012 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum013 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum014 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum012 (mem086 Elkies28.K28R086.datum012 hm0) ⟨17229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum013 (mem086 Elkies28.K28R086.datum013 hm1) ⟨17230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum014 (mem086 Elkies28.K28R086.datum014 hm2) ⟨17231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136528

namespace Row136529
local instance : Fact (Nat.Prime 189887) := ⟨Elkies28.K28R086.datum017.prime⟩
noncomputable def split : SplitData 189887 where
  t0 := Elkies28.K28R086.datum017.translatedRoot
  t1 := Elkies28.K28R086.datum018.translatedRoot
  t2 := Elkies28.K28R086.datum019.translatedRoot
  exponent := Elkies28.K28R086.datum017.exponent
  root0 := Elkies28.K28R086.datum017.root
  root1 := Elkies28.K28R086.datum018.root
  root2 := Elkies28.K28R086.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17234, by decide⟩ ⟨17235, by decide⟩ ⟨17236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136529) = [(17234, 2), (17235, 2), (17236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum017 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum018 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum019 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum017 (mem086 Elkies28.K28R086.datum017 hm0) ⟨17234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum018 (mem086 Elkies28.K28R086.datum018 hm1) ⟨17235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum019 (mem086 Elkies28.K28R086.datum019 hm2) ⟨17236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136529

namespace Row136530
local instance : Fact (Nat.Prime 189989) := ⟨Elkies28.K28R086.datum024.prime⟩
noncomputable def split : SplitData 189989 where
  t0 := Elkies28.K28R086.datum024.translatedRoot
  t1 := Elkies28.K28R086.datum025.translatedRoot
  t2 := Elkies28.K28R086.datum026.translatedRoot
  exponent := Elkies28.K28R086.datum024.exponent
  root0 := Elkies28.K28R086.datum024.root
  root1 := Elkies28.K28R086.datum025.root
  root2 := Elkies28.K28R086.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17241, by decide⟩ ⟨17242, by decide⟩ ⟨17243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136530) = [(17241, 2), (17242, 2), (17243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum024 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum025 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum026 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum024 (mem086 Elkies28.K28R086.datum024 hm0) ⟨17241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum025 (mem086 Elkies28.K28R086.datum025 hm1) ⟨17242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum026 (mem086 Elkies28.K28R086.datum026 hm2) ⟨17243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136530

namespace Row136531
local instance : Fact (Nat.Prime 190031) := ⟨Elkies28.K28R086.datum027.prime⟩
noncomputable def split : SplitData 190031 where
  t0 := Elkies28.K28R086.datum027.translatedRoot
  t1 := Elkies28.K28R086.datum028.translatedRoot
  t2 := Elkies28.K28R086.datum029.translatedRoot
  exponent := Elkies28.K28R086.datum027.exponent
  root0 := Elkies28.K28R086.datum027.root
  root1 := Elkies28.K28R086.datum028.root
  root2 := Elkies28.K28R086.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17244, by decide⟩ ⟨17245, by decide⟩ ⟨17246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136531) = [(17244, 2), (17245, 2), (17246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum027 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum028 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum029 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum027 (mem086 Elkies28.K28R086.datum027 hm0) ⟨17244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum028 (mem086 Elkies28.K28R086.datum028 hm1) ⟨17245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum029 (mem086 Elkies28.K28R086.datum029 hm2) ⟨17246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136531

namespace Row136532
local instance : Fact (Nat.Prime 190271) := ⟨Elkies28.K28R086.datum038.prime⟩
noncomputable def split : SplitData 190271 where
  t0 := Elkies28.K28R086.datum038.translatedRoot
  t1 := Elkies28.K28R086.datum039.translatedRoot
  t2 := Elkies28.K28R086.datum040.translatedRoot
  exponent := Elkies28.K28R086.datum038.exponent
  root0 := Elkies28.K28R086.datum038.root
  root1 := Elkies28.K28R086.datum039.root
  root2 := Elkies28.K28R086.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17255, by decide⟩ ⟨17256, by decide⟩ ⟨17257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136532) = [(17255, 2), (17256, 2), (17257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum038 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum039 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum040 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum038 (mem086 Elkies28.K28R086.datum038 hm0) ⟨17255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum039 (mem086 Elkies28.K28R086.datum039 hm1) ⟨17256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum040 (mem086 Elkies28.K28R086.datum040 hm2) ⟨17257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136532

namespace Row136533
local instance : Fact (Nat.Prime 190321) := ⟨Elkies28.K28R086.datum043.prime⟩
noncomputable def split : SplitData 190321 where
  t0 := Elkies28.K28R086.datum043.translatedRoot
  t1 := Elkies28.K28R086.datum044.translatedRoot
  t2 := Elkies28.K28R086.datum045.translatedRoot
  exponent := Elkies28.K28R086.datum043.exponent
  root0 := Elkies28.K28R086.datum043.root
  root1 := Elkies28.K28R086.datum044.root
  root2 := Elkies28.K28R086.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17260, by decide⟩ ⟨17261, by decide⟩ ⟨17262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136533) = [(17260, 2), (17261, 2), (17262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum043 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum044 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum045 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum043 (mem086 Elkies28.K28R086.datum043 hm0) ⟨17260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum044 (mem086 Elkies28.K28R086.datum044 hm1) ⟨17261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum045 (mem086 Elkies28.K28R086.datum045 hm2) ⟨17262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136533

namespace Row136534
local instance : Fact (Nat.Prime 190357) := ⟨Elkies28.K28R086.datum048.prime⟩
noncomputable def split : SplitData 190357 where
  t0 := Elkies28.K28R086.datum048.translatedRoot
  t1 := Elkies28.K28R086.datum049.translatedRoot
  t2 := Elkies28.K28R086.datum050.translatedRoot
  exponent := Elkies28.K28R086.datum048.exponent
  root0 := Elkies28.K28R086.datum048.root
  root1 := Elkies28.K28R086.datum049.root
  root2 := Elkies28.K28R086.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17265, by decide⟩ ⟨17266, by decide⟩ ⟨17267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136534) = [(17265, 2), (17266, 2), (17267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum048 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum049 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum050 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum048 (mem086 Elkies28.K28R086.datum048 hm0) ⟨17265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum049 (mem086 Elkies28.K28R086.datum049 hm1) ⟨17266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum050 (mem086 Elkies28.K28R086.datum050 hm2) ⟨17267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136534

namespace Row136535
local instance : Fact (Nat.Prime 190369) := ⟨Elkies28.K28R086.datum051.prime⟩
noncomputable def split : SplitData 190369 where
  t0 := Elkies28.K28R086.datum051.translatedRoot
  t1 := Elkies28.K28R086.datum052.translatedRoot
  t2 := Elkies28.K28R086.datum053.translatedRoot
  exponent := Elkies28.K28R086.datum051.exponent
  root0 := Elkies28.K28R086.datum051.root
  root1 := Elkies28.K28R086.datum052.root
  root2 := Elkies28.K28R086.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17268, by decide⟩ ⟨17269, by decide⟩ ⟨17270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136535) = [(17268, 2), (17269, 2), (17270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum051 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum052 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum053 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum051 (mem086 Elkies28.K28R086.datum051 hm0) ⟨17268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum052 (mem086 Elkies28.K28R086.datum052 hm1) ⟨17269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum053 (mem086 Elkies28.K28R086.datum053 hm2) ⟨17270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136535

namespace Row136536
local instance : Fact (Nat.Prime 190633) := ⟨Elkies28.K28R086.datum063.prime⟩
noncomputable def split : SplitData 190633 where
  t0 := Elkies28.K28R086.datum063.translatedRoot
  t1 := Elkies28.K28R086.datum064.translatedRoot
  t2 := Elkies28.K28R086.datum065.translatedRoot
  exponent := Elkies28.K28R086.datum063.exponent
  root0 := Elkies28.K28R086.datum063.root
  root1 := Elkies28.K28R086.datum064.root
  root2 := Elkies28.K28R086.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17280, by decide⟩ ⟨17281, by decide⟩ ⟨17282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136536) = [(17280, 2), (17281, 2), (17282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum063 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum064 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum065 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum063 (mem086 Elkies28.K28R086.datum063 hm0) ⟨17280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum064 (mem086 Elkies28.K28R086.datum064 hm1) ⟨17281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum065 (mem086 Elkies28.K28R086.datum065 hm2) ⟨17282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136536

namespace Row136537
local instance : Fact (Nat.Prime 190699) := ⟨Elkies28.K28R086.datum066.prime⟩
noncomputable def split : SplitData 190699 where
  t0 := Elkies28.K28R086.datum066.translatedRoot
  t1 := Elkies28.K28R086.datum067.translatedRoot
  t2 := Elkies28.K28R086.datum068.translatedRoot
  exponent := Elkies28.K28R086.datum066.exponent
  root0 := Elkies28.K28R086.datum066.root
  root1 := Elkies28.K28R086.datum067.root
  root2 := Elkies28.K28R086.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17283, by decide⟩ ⟨17284, by decide⟩ ⟨17285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136537) = [(17283, 2), (17284, 2), (17285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum066 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum067 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum068 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum066 (mem086 Elkies28.K28R086.datum066 hm0) ⟨17283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum067 (mem086 Elkies28.K28R086.datum067 hm1) ⟨17284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum068 (mem086 Elkies28.K28R086.datum068 hm2) ⟨17285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136537

namespace Row136538
local instance : Fact (Nat.Prime 190769) := ⟨Elkies28.K28R086.datum070.prime⟩
noncomputable def split : SplitData 190769 where
  t0 := Elkies28.K28R086.datum070.translatedRoot
  t1 := Elkies28.K28R086.datum071.translatedRoot
  t2 := Elkies28.K28R086.datum072.translatedRoot
  exponent := Elkies28.K28R086.datum070.exponent
  root0 := Elkies28.K28R086.datum070.root
  root1 := Elkies28.K28R086.datum071.root
  root2 := Elkies28.K28R086.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17287, by decide⟩ ⟨17288, by decide⟩ ⟨17289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136538) = [(17287, 2), (17288, 2), (17289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum070 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum071 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum072 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum070 (mem086 Elkies28.K28R086.datum070 hm0) ⟨17287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum071 (mem086 Elkies28.K28R086.datum071 hm1) ⟨17288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum072 (mem086 Elkies28.K28R086.datum072 hm2) ⟨17289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136538

namespace Row136539
local instance : Fact (Nat.Prime 190829) := ⟨Elkies28.K28R086.datum075.prime⟩
noncomputable def split : SplitData 190829 where
  t0 := Elkies28.K28R086.datum075.translatedRoot
  t1 := Elkies28.K28R086.datum076.translatedRoot
  t2 := Elkies28.K28R086.datum077.translatedRoot
  exponent := Elkies28.K28R086.datum075.exponent
  root0 := Elkies28.K28R086.datum075.root
  root1 := Elkies28.K28R086.datum076.root
  root2 := Elkies28.K28R086.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17292, by decide⟩ ⟨17293, by decide⟩ ⟨17294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136539) = [(17292, 2), (17293, 2), (17294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum075 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum076 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum077 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum075 (mem086 Elkies28.K28R086.datum075 hm0) ⟨17292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum076 (mem086 Elkies28.K28R086.datum076 hm1) ⟨17293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum077 (mem086 Elkies28.K28R086.datum077 hm2) ⟨17294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136539

namespace Row136540
local instance : Fact (Nat.Prime 191071) := ⟨Elkies28.K28R086.datum086.prime⟩
noncomputable def split : SplitData 191071 where
  t0 := Elkies28.K28R086.datum086.translatedRoot
  t1 := Elkies28.K28R086.datum087.translatedRoot
  t2 := Elkies28.K28R086.datum088.translatedRoot
  exponent := Elkies28.K28R086.datum086.exponent
  root0 := Elkies28.K28R086.datum086.root
  root1 := Elkies28.K28R086.datum087.root
  root2 := Elkies28.K28R086.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17303, by decide⟩ ⟨17304, by decide⟩ ⟨17305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136540) = [(17303, 2), (17304, 2), (17305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum086 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum087 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum088 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum086 (mem086 Elkies28.K28R086.datum086 hm0) ⟨17303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum087 (mem086 Elkies28.K28R086.datum087 hm1) ⟨17304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum088 (mem086 Elkies28.K28R086.datum088 hm2) ⟨17305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136540

namespace Row136541
local instance : Fact (Nat.Prime 191099) := ⟨Elkies28.K28R086.datum090.prime⟩
noncomputable def split : SplitData 191099 where
  t0 := Elkies28.K28R086.datum090.translatedRoot
  t1 := Elkies28.K28R086.datum091.translatedRoot
  t2 := Elkies28.K28R086.datum092.translatedRoot
  exponent := Elkies28.K28R086.datum090.exponent
  root0 := Elkies28.K28R086.datum090.root
  root1 := Elkies28.K28R086.datum091.root
  root2 := Elkies28.K28R086.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17307, by decide⟩ ⟨17308, by decide⟩ ⟨17309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136541) = [(17307, 2), (17308, 2), (17309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum090 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum091 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum092 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum090 (mem086 Elkies28.K28R086.datum090 hm0) ⟨17307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum091 (mem086 Elkies28.K28R086.datum091 hm1) ⟨17308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum092 (mem086 Elkies28.K28R086.datum092 hm2) ⟨17309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136541

namespace Row136542
local instance : Fact (Nat.Prime 191119) := ⟨Elkies28.K28R086.datum093.prime⟩
noncomputable def split : SplitData 191119 where
  t0 := Elkies28.K28R086.datum093.translatedRoot
  t1 := Elkies28.K28R086.datum094.translatedRoot
  t2 := Elkies28.K28R086.datum095.translatedRoot
  exponent := Elkies28.K28R086.datum093.exponent
  root0 := Elkies28.K28R086.datum093.root
  root1 := Elkies28.K28R086.datum094.root
  root2 := Elkies28.K28R086.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17310, by decide⟩ ⟨17311, by decide⟩ ⟨17312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136542) = [(17310, 2), (17311, 2), (17312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum093 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum094 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum095 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum093 (mem086 Elkies28.K28R086.datum093 hm0) ⟨17310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum094 (mem086 Elkies28.K28R086.datum094 hm1) ⟨17311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum095 (mem086 Elkies28.K28R086.datum095 hm2) ⟨17312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136542

namespace Row136543
local instance : Fact (Nat.Prime 191123) := ⟨Elkies28.K28R086.datum096.prime⟩
noncomputable def split : SplitData 191123 where
  t0 := Elkies28.K28R086.datum096.translatedRoot
  t1 := Elkies28.K28R086.datum097.translatedRoot
  t2 := Elkies28.K28R086.datum098.translatedRoot
  exponent := Elkies28.K28R086.datum096.exponent
  root0 := Elkies28.K28R086.datum096.root
  root1 := Elkies28.K28R086.datum097.root
  root2 := Elkies28.K28R086.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17313, by decide⟩ ⟨17314, by decide⟩ ⟨17315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136543) = [(17313, 2), (17314, 2), (17315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum096 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum097 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum098 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum096 (mem086 Elkies28.K28R086.datum096 hm0) ⟨17313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum097 (mem086 Elkies28.K28R086.datum097 hm1) ⟨17314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum098 (mem086 Elkies28.K28R086.datum098 hm2) ⟨17315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136543

namespace Row136544
local instance : Fact (Nat.Prime 191189) := ⟨Elkies28.K28R086.datum103.prime⟩
noncomputable def split : SplitData 191189 where
  t0 := Elkies28.K28R086.datum103.translatedRoot
  t1 := Elkies28.K28R086.datum104.translatedRoot
  t2 := Elkies28.K28R086.datum105.translatedRoot
  exponent := Elkies28.K28R086.datum103.exponent
  root0 := Elkies28.K28R086.datum103.root
  root1 := Elkies28.K28R086.datum104.root
  root2 := Elkies28.K28R086.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17320, by decide⟩ ⟨17321, by decide⟩ ⟨17322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136544) = [(17320, 2), (17321, 2), (17322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum103 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum104 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum105 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum103 (mem086 Elkies28.K28R086.datum103 hm0) ⟨17320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum104 (mem086 Elkies28.K28R086.datum104 hm1) ⟨17321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum105 (mem086 Elkies28.K28R086.datum105 hm2) ⟨17322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136544

namespace Row136545
local instance : Fact (Nat.Prime 191251) := ⟨Elkies28.K28R086.datum108.prime⟩
noncomputable def split : SplitData 191251 where
  t0 := Elkies28.K28R086.datum108.translatedRoot
  t1 := Elkies28.K28R086.datum109.translatedRoot
  t2 := Elkies28.K28R086.datum110.translatedRoot
  exponent := Elkies28.K28R086.datum108.exponent
  root0 := Elkies28.K28R086.datum108.root
  root1 := Elkies28.K28R086.datum109.root
  root2 := Elkies28.K28R086.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17325, by decide⟩ ⟨17326, by decide⟩ ⟨17327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136545) = [(17325, 2), (17326, 2), (17327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum108 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum109 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum110 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum108 (mem086 Elkies28.K28R086.datum108 hm0) ⟨17325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum109 (mem086 Elkies28.K28R086.datum109 hm1) ⟨17326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum110 (mem086 Elkies28.K28R086.datum110 hm2) ⟨17327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136545

namespace Row136546
local instance : Fact (Nat.Prime 191297) := ⟨Elkies28.K28R086.datum111.prime⟩
noncomputable def split : SplitData 191297 where
  t0 := Elkies28.K28R086.datum111.translatedRoot
  t1 := Elkies28.K28R086.datum112.translatedRoot
  t2 := Elkies28.K28R086.datum113.translatedRoot
  exponent := Elkies28.K28R086.datum111.exponent
  root0 := Elkies28.K28R086.datum111.root
  root1 := Elkies28.K28R086.datum112.root
  root2 := Elkies28.K28R086.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17328, by decide⟩ ⟨17329, by decide⟩ ⟨17330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136546) = [(17328, 2), (17329, 2), (17330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum111 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum112 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum113 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum111 (mem086 Elkies28.K28R086.datum111 hm0) ⟨17328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum112 (mem086 Elkies28.K28R086.datum112 hm1) ⟨17329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum113 (mem086 Elkies28.K28R086.datum113 hm2) ⟨17330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136546

namespace Row136547
local instance : Fact (Nat.Prime 191299) := ⟨Elkies28.K28R086.datum114.prime⟩
noncomputable def split : SplitData 191299 where
  t0 := Elkies28.K28R086.datum114.translatedRoot
  t1 := Elkies28.K28R086.datum115.translatedRoot
  t2 := Elkies28.K28R086.datum116.translatedRoot
  exponent := Elkies28.K28R086.datum114.exponent
  root0 := Elkies28.K28R086.datum114.root
  root1 := Elkies28.K28R086.datum115.root
  root2 := Elkies28.K28R086.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17331, by decide⟩ ⟨17332, by decide⟩ ⟨17333, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136547) = [(17331, 2), (17332, 2), (17333, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum114 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum115 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum116 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum114 (mem086 Elkies28.K28R086.datum114 hm0) ⟨17331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum115 (mem086 Elkies28.K28R086.datum115 hm1) ⟨17332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum116 (mem086 Elkies28.K28R086.datum116 hm2) ⟨17333, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136547

def part000 : List (Fin 149155) := [rowFin 136448, rowFin 136449, rowFin 136450, rowFin 136451, rowFin 136452, rowFin 136453, rowFin 136454, rowFin 136455, rowFin 136456, rowFin 136457]

def part001 : List (Fin 149155) := [rowFin 136458, rowFin 136459, rowFin 136460, rowFin 136461, rowFin 136462, rowFin 136463, rowFin 136464, rowFin 136465, rowFin 136466, rowFin 136467]

def part002 : List (Fin 149155) := [rowFin 136468, rowFin 136469, rowFin 136470, rowFin 136471, rowFin 136472, rowFin 136473, rowFin 136474, rowFin 136475, rowFin 136476, rowFin 136477]

def part003 : List (Fin 149155) := [rowFin 136478, rowFin 136479, rowFin 136480, rowFin 136481, rowFin 136482, rowFin 136483, rowFin 136484, rowFin 136485, rowFin 136486, rowFin 136487]

def part004 : List (Fin 149155) := [rowFin 136488, rowFin 136489, rowFin 136490, rowFin 136491, rowFin 136492, rowFin 136493, rowFin 136494, rowFin 136495, rowFin 136496, rowFin 136497]

def part005 : List (Fin 149155) := [rowFin 136498, rowFin 136499, rowFin 136500, rowFin 136501, rowFin 136502, rowFin 136503, rowFin 136504, rowFin 136505, rowFin 136506, rowFin 136507]

def part006 : List (Fin 149155) := [rowFin 136508, rowFin 136509, rowFin 136510, rowFin 136511, rowFin 136512, rowFin 136513, rowFin 136514, rowFin 136515, rowFin 136516, rowFin 136517]

def part007 : List (Fin 149155) := [rowFin 136518, rowFin 136519, rowFin 136520, rowFin 136521, rowFin 136522, rowFin 136523, rowFin 136524, rowFin 136525, rowFin 136526, rowFin 136527]

def part008 : List (Fin 149155) := [rowFin 136528, rowFin 136529, rowFin 136530, rowFin 136531, rowFin 136532, rowFin 136533, rowFin 136534, rowFin 136535, rowFin 136536, rowFin 136537]

def part009 : List (Fin 149155) := [rowFin 136538, rowFin 136539, rowFin 136540, rowFin 136541, rowFin 136542, rowFin 136543, rowFin 136544, rowFin 136545, rowFin 136546, rowFin 136547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136448.done (And.intro Row136449.done (And.intro Row136450.done (And.intro Row136451.done (And.intro Row136452.done (And.intro Row136453.done (And.intro Row136454.done (And.intro Row136455.done (And.intro Row136456.done (Row136457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136458.done (And.intro Row136459.done (And.intro Row136460.done (And.intro Row136461.done (And.intro Row136462.done (And.intro Row136463.done (And.intro Row136464.done (And.intro Row136465.done (And.intro Row136466.done (Row136467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136468.done (And.intro Row136469.done (And.intro Row136470.done (And.intro Row136471.done (And.intro Row136472.done (And.intro Row136473.done (And.intro Row136474.done (And.intro Row136475.done (And.intro Row136476.done (Row136477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136478.done (And.intro Row136479.done (And.intro Row136480.done (And.intro Row136481.done (And.intro Row136482.done (And.intro Row136483.done (And.intro Row136484.done (And.intro Row136485.done (And.intro Row136486.done (Row136487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136488.done (And.intro Row136489.done (And.intro Row136490.done (And.intro Row136491.done (And.intro Row136492.done (And.intro Row136493.done (And.intro Row136494.done (And.intro Row136495.done (And.intro Row136496.done (Row136497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136498.done (And.intro Row136499.done (And.intro Row136500.done (And.intro Row136501.done (And.intro Row136502.done (And.intro Row136503.done (And.intro Row136504.done (And.intro Row136505.done (And.intro Row136506.done (Row136507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136508.done (And.intro Row136509.done (And.intro Row136510.done (And.intro Row136511.done (And.intro Row136512.done (And.intro Row136513.done (And.intro Row136514.done (And.intro Row136515.done (And.intro Row136516.done (Row136517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136518.done (And.intro Row136519.done (And.intro Row136520.done (And.intro Row136521.done (And.intro Row136522.done (And.intro Row136523.done (And.intro Row136524.done (And.intro Row136525.done (And.intro Row136526.done (Row136527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136528.done (And.intro Row136529.done (And.intro Row136530.done (And.intro Row136531.done (And.intro Row136532.done (And.intro Row136533.done (And.intro Row136534.done (And.intro Row136535.done (And.intro Row136536.done (Row136537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136538.done (And.intro Row136539.done (And.intro Row136540.done (And.intro Row136541.done (And.intro Row136542.done (And.intro Row136543.done (And.intro Row136544.done (And.intro Row136545.done (And.intro Row136546.done (Row136547.done)))))))))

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
end Elkies28.ScalarShards.G029
