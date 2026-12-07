import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q043
import roots.K28Q044

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G059
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem173 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C173.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem174 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C174.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem175 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C175.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))

private lemma mem176 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C176.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

namespace Row139448
local instance : Fact (Nat.Prime 413087) := ⟨Elkies28.K28Q043.datum160.prime⟩
noncomputable def split : SplitData 413087 where
  t0 := Elkies28.K28Q043.datum160.translatedRoot
  t1 := Elkies28.K28Q043.datum161.translatedRoot
  t2 := Elkies28.K28Q043.datum162.translatedRoot
  exponent := Elkies28.K28Q043.datum160.exponent
  root0 := Elkies28.K28Q043.datum160.root
  root1 := Elkies28.K28Q043.datum161.root
  root2 := Elkies28.K28Q043.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34777, by decide⟩ ⟨34778, by decide⟩ ⟨34779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139448) = [(34777, 2), (34778, 2), (34779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum160 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum161 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum162 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum160 (mem173 Elkies28.K28Q043.datum160 hm0) ⟨34777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum161 (mem173 Elkies28.K28Q043.datum161 hm1) ⟨34778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum162 (mem173 Elkies28.K28Q043.datum162 hm2) ⟨34779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139448

namespace Row139449
local instance : Fact (Nat.Prime 413111) := ⟨Elkies28.K28Q043.datum165.prime⟩
noncomputable def split : SplitData 413111 where
  t0 := Elkies28.K28Q043.datum165.translatedRoot
  t1 := Elkies28.K28Q043.datum166.translatedRoot
  t2 := Elkies28.K28Q043.datum167.translatedRoot
  exponent := Elkies28.K28Q043.datum165.exponent
  root0 := Elkies28.K28Q043.datum165.root
  root1 := Elkies28.K28Q043.datum166.root
  root2 := Elkies28.K28Q043.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34782, by decide⟩ ⟨34783, by decide⟩ ⟨34784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139449) = [(34782, 2), (34783, 2), (34784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum165 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum166 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum167 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum165 (mem173 Elkies28.K28Q043.datum165 hm0) ⟨34782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum166 (mem173 Elkies28.K28Q043.datum166 hm1) ⟨34783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum167 (mem173 Elkies28.K28Q043.datum167 hm2) ⟨34784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139449

namespace Row139450
local instance : Fact (Nat.Prime 413183) := ⟨Elkies28.K28Q043.datum172.prime⟩
noncomputable def split : SplitData 413183 where
  t0 := Elkies28.K28Q043.datum172.translatedRoot
  t1 := Elkies28.K28Q043.datum173.translatedRoot
  t2 := Elkies28.K28Q043.datum174.translatedRoot
  exponent := Elkies28.K28Q043.datum172.exponent
  root0 := Elkies28.K28Q043.datum172.root
  root1 := Elkies28.K28Q043.datum173.root
  root2 := Elkies28.K28Q043.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34789, by decide⟩ ⟨34790, by decide⟩ ⟨34791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139450) = [(34789, 2), (34790, 2), (34791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum172 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum173 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum174 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum172 (mem173 Elkies28.K28Q043.datum172 hm0) ⟨34789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum173 (mem173 Elkies28.K28Q043.datum173 hm1) ⟨34790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum174 (mem173 Elkies28.K28Q043.datum174 hm2) ⟨34791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139450

namespace Row139451
local instance : Fact (Nat.Prime 413251) := ⟨Elkies28.K28Q043.datum178.prime⟩
noncomputable def split : SplitData 413251 where
  t0 := Elkies28.K28Q043.datum178.translatedRoot
  t1 := Elkies28.K28Q043.datum179.translatedRoot
  t2 := Elkies28.K28Q043.datum180.translatedRoot
  exponent := Elkies28.K28Q043.datum178.exponent
  root0 := Elkies28.K28Q043.datum178.root
  root1 := Elkies28.K28Q043.datum179.root
  root2 := Elkies28.K28Q043.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34795, by decide⟩ ⟨34796, by decide⟩ ⟨34797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139451) = [(34795, 2), (34796, 2), (34797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum178 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum179 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum180 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum178 (mem173 Elkies28.K28Q043.datum178 hm0) ⟨34795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum179 (mem173 Elkies28.K28Q043.datum179 hm1) ⟨34796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum180 (mem173 Elkies28.K28Q043.datum180 hm2) ⟨34797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139451

namespace Row139452
local instance : Fact (Nat.Prime 413267) := ⟨Elkies28.K28Q043.datum181.prime⟩
noncomputable def split : SplitData 413267 where
  t0 := Elkies28.K28Q043.datum181.translatedRoot
  t1 := Elkies28.K28Q043.datum182.translatedRoot
  t2 := Elkies28.K28Q043.datum183.translatedRoot
  exponent := Elkies28.K28Q043.datum181.exponent
  root0 := Elkies28.K28Q043.datum181.root
  root1 := Elkies28.K28Q043.datum182.root
  root2 := Elkies28.K28Q043.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34798, by decide⟩ ⟨34799, by decide⟩ ⟨34800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139452) = [(34798, 2), (34799, 2), (34800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum181 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum182 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum183 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum181 (mem173 Elkies28.K28Q043.datum181 hm0) ⟨34798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum182 (mem173 Elkies28.K28Q043.datum182 hm1) ⟨34799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum183 (mem174 Elkies28.K28Q043.datum183 hm2) ⟨34800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139452

namespace Row139453
local instance : Fact (Nat.Prime 413477) := ⟨Elkies28.K28Q043.datum190.prime⟩
noncomputable def split : SplitData 413477 where
  t0 := Elkies28.K28Q043.datum190.translatedRoot
  t1 := Elkies28.K28Q043.datum191.translatedRoot
  t2 := Elkies28.K28Q043.datum192.translatedRoot
  exponent := Elkies28.K28Q043.datum190.exponent
  root0 := Elkies28.K28Q043.datum190.root
  root1 := Elkies28.K28Q043.datum191.root
  root2 := Elkies28.K28Q043.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34807, by decide⟩ ⟨34808, by decide⟩ ⟨34809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139453) = [(34807, 2), (34808, 2), (34809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum190 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum191 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum192 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum190 (mem174 Elkies28.K28Q043.datum190 hm0) ⟨34807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum191 (mem174 Elkies28.K28Q043.datum191 hm1) ⟨34808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum192 (mem174 Elkies28.K28Q043.datum192 hm2) ⟨34809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139453

namespace Row139454
local instance : Fact (Nat.Prime 413587) := ⟨Elkies28.K28Q043.datum197.prime⟩
noncomputable def split : SplitData 413587 where
  t0 := Elkies28.K28Q043.datum197.translatedRoot
  t1 := Elkies28.K28Q043.datum198.translatedRoot
  t2 := Elkies28.K28Q043.datum199.translatedRoot
  exponent := Elkies28.K28Q043.datum197.exponent
  root0 := Elkies28.K28Q043.datum197.root
  root1 := Elkies28.K28Q043.datum198.root
  root2 := Elkies28.K28Q043.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34814, by decide⟩ ⟨34815, by decide⟩ ⟨34816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139454) = [(34814, 2), (34815, 2), (34816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum197 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum198 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum199 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum197 (mem174 Elkies28.K28Q043.datum197 hm0) ⟨34814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum198 (mem174 Elkies28.K28Q043.datum198 hm1) ⟨34815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum199 (mem174 Elkies28.K28Q043.datum199 hm2) ⟨34816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139454

namespace Row139455
local instance : Fact (Nat.Prime 413683) := ⟨Elkies28.K28Q043.datum202.prime⟩
noncomputable def split : SplitData 413683 where
  t0 := Elkies28.K28Q043.datum202.translatedRoot
  t1 := Elkies28.K28Q043.datum203.translatedRoot
  t2 := Elkies28.K28Q043.datum204.translatedRoot
  exponent := Elkies28.K28Q043.datum202.exponent
  root0 := Elkies28.K28Q043.datum202.root
  root1 := Elkies28.K28Q043.datum203.root
  root2 := Elkies28.K28Q043.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34819, by decide⟩ ⟨34820, by decide⟩ ⟨34821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139455) = [(34819, 2), (34820, 2), (34821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum202 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum203 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum204 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum202 (mem174 Elkies28.K28Q043.datum202 hm0) ⟨34819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum203 (mem174 Elkies28.K28Q043.datum203 hm1) ⟨34820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum204 (mem174 Elkies28.K28Q043.datum204 hm2) ⟨34821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139455

namespace Row139456
local instance : Fact (Nat.Prime 413711) := ⟨Elkies28.K28Q043.datum206.prime⟩
noncomputable def split : SplitData 413711 where
  t0 := Elkies28.K28Q043.datum206.translatedRoot
  t1 := Elkies28.K28Q043.datum207.translatedRoot
  t2 := Elkies28.K28Q043.datum208.translatedRoot
  exponent := Elkies28.K28Q043.datum206.exponent
  root0 := Elkies28.K28Q043.datum206.root
  root1 := Elkies28.K28Q043.datum207.root
  root2 := Elkies28.K28Q043.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34823, by decide⟩ ⟨34824, by decide⟩ ⟨34825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139456) = [(34823, 2), (34824, 2), (34825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum206 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum207 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum208 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum206 (mem174 Elkies28.K28Q043.datum206 hm0) ⟨34823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum207 (mem174 Elkies28.K28Q043.datum207 hm1) ⟨34824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum208 (mem174 Elkies28.K28Q043.datum208 hm2) ⟨34825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139456

namespace Row139457
local instance : Fact (Nat.Prime 413713) := ⟨Elkies28.K28Q043.datum209.prime⟩
noncomputable def split : SplitData 413713 where
  t0 := Elkies28.K28Q043.datum209.translatedRoot
  t1 := Elkies28.K28Q043.datum210.translatedRoot
  t2 := Elkies28.K28Q043.datum211.translatedRoot
  exponent := Elkies28.K28Q043.datum209.exponent
  root0 := Elkies28.K28Q043.datum209.root
  root1 := Elkies28.K28Q043.datum210.root
  root2 := Elkies28.K28Q043.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34826, by decide⟩ ⟨34827, by decide⟩ ⟨34828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139457) = [(34826, 2), (34827, 2), (34828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum209 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum210 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum211 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum209 (mem174 Elkies28.K28Q043.datum209 hm0) ⟨34826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum210 (mem174 Elkies28.K28Q043.datum210 hm1) ⟨34827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum211 (mem174 Elkies28.K28Q043.datum211 hm2) ⟨34828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139457

namespace Row139458
local instance : Fact (Nat.Prime 413759) := ⟨Elkies28.K28Q043.datum214.prime⟩
noncomputable def split : SplitData 413759 where
  t0 := Elkies28.K28Q043.datum214.translatedRoot
  t1 := Elkies28.K28Q043.datum215.translatedRoot
  t2 := Elkies28.K28Q043.datum216.translatedRoot
  exponent := Elkies28.K28Q043.datum214.exponent
  root0 := Elkies28.K28Q043.datum214.root
  root1 := Elkies28.K28Q043.datum215.root
  root2 := Elkies28.K28Q043.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34831, by decide⟩ ⟨34832, by decide⟩ ⟨34833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139458) = [(34831, 2), (34832, 2), (34833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum214 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum215 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum216 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum214 (mem174 Elkies28.K28Q043.datum214 hm0) ⟨34831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum215 (mem174 Elkies28.K28Q043.datum215 hm1) ⟨34832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum216 (mem174 Elkies28.K28Q043.datum216 hm2) ⟨34833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139458

namespace Row139459
local instance : Fact (Nat.Prime 413783) := ⟨Elkies28.K28Q043.datum218.prime⟩
noncomputable def split : SplitData 413783 where
  t0 := Elkies28.K28Q043.datum218.translatedRoot
  t1 := Elkies28.K28Q043.datum219.translatedRoot
  t2 := Elkies28.K28Q043.datum220.translatedRoot
  exponent := Elkies28.K28Q043.datum218.exponent
  root0 := Elkies28.K28Q043.datum218.root
  root1 := Elkies28.K28Q043.datum219.root
  root2 := Elkies28.K28Q043.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34835, by decide⟩ ⟨34836, by decide⟩ ⟨34837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139459) = [(34835, 2), (34836, 2), (34837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum218 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum219 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum220 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum218 (mem174 Elkies28.K28Q043.datum218 hm0) ⟨34835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum219 (mem174 Elkies28.K28Q043.datum219 hm1) ⟨34836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum220 (mem174 Elkies28.K28Q043.datum220 hm2) ⟨34837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139459

namespace Row139460
local instance : Fact (Nat.Prime 413849) := ⟨Elkies28.K28Q043.datum222.prime⟩
noncomputable def split : SplitData 413849 where
  t0 := Elkies28.K28Q043.datum222.translatedRoot
  t1 := Elkies28.K28Q043.datum223.translatedRoot
  t2 := Elkies28.K28Q043.datum224.translatedRoot
  exponent := Elkies28.K28Q043.datum222.exponent
  root0 := Elkies28.K28Q043.datum222.root
  root1 := Elkies28.K28Q043.datum223.root
  root2 := Elkies28.K28Q043.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34839, by decide⟩ ⟨34840, by decide⟩ ⟨34841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139460) = [(34839, 2), (34840, 2), (34841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum222 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum223 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum224 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum222 (mem174 Elkies28.K28Q043.datum222 hm0) ⟨34839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum223 (mem174 Elkies28.K28Q043.datum223 hm1) ⟨34840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum224 (mem174 Elkies28.K28Q043.datum224 hm2) ⟨34841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139460

namespace Row139461
local instance : Fact (Nat.Prime 413863) := ⟨Elkies28.K28Q043.datum225.prime⟩
noncomputable def split : SplitData 413863 where
  t0 := Elkies28.K28Q043.datum225.translatedRoot
  t1 := Elkies28.K28Q043.datum226.translatedRoot
  t2 := Elkies28.K28Q043.datum227.translatedRoot
  exponent := Elkies28.K28Q043.datum225.exponent
  root0 := Elkies28.K28Q043.datum225.root
  root1 := Elkies28.K28Q043.datum226.root
  root2 := Elkies28.K28Q043.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34842, by decide⟩ ⟨34843, by decide⟩ ⟨34844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139461) = [(34842, 2), (34843, 2), (34844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum225 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum226 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum227 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum225 (mem174 Elkies28.K28Q043.datum225 hm0) ⟨34842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum226 (mem174 Elkies28.K28Q043.datum226 hm1) ⟨34843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum227 (mem174 Elkies28.K28Q043.datum227 hm2) ⟨34844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139461

namespace Row139462
local instance : Fact (Nat.Prime 413911) := ⟨Elkies28.K28Q043.datum232.prime⟩
noncomputable def split : SplitData 413911 where
  t0 := Elkies28.K28Q043.datum232.translatedRoot
  t1 := Elkies28.K28Q043.datum233.translatedRoot
  t2 := Elkies28.K28Q043.datum234.translatedRoot
  exponent := Elkies28.K28Q043.datum232.exponent
  root0 := Elkies28.K28Q043.datum232.root
  root1 := Elkies28.K28Q043.datum233.root
  root2 := Elkies28.K28Q043.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34849, by decide⟩ ⟨34850, by decide⟩ ⟨34851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139462) = [(34849, 2), (34850, 2), (34851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum232 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum233 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum234 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum232 (mem174 Elkies28.K28Q043.datum232 hm0) ⟨34849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum233 (mem174 Elkies28.K28Q043.datum233 hm1) ⟨34850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum234 (mem174 Elkies28.K28Q043.datum234 hm2) ⟨34851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139462

namespace Row139463
local instance : Fact (Nat.Prime 414097) := ⟨Elkies28.K28Q043.datum241.prime⟩
noncomputable def split : SplitData 414097 where
  t0 := Elkies28.K28Q043.datum241.translatedRoot
  t1 := Elkies28.K28Q043.datum242.translatedRoot
  t2 := Elkies28.K28Q043.datum243.translatedRoot
  exponent := Elkies28.K28Q043.datum241.exponent
  root0 := Elkies28.K28Q043.datum241.root
  root1 := Elkies28.K28Q043.datum242.root
  root2 := Elkies28.K28Q043.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34858, by decide⟩ ⟨34859, by decide⟩ ⟨34860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139463) = [(34858, 2), (34859, 2), (34860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum241 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum242 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum243 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum241 (mem174 Elkies28.K28Q043.datum241 hm0) ⟨34858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum242 (mem174 Elkies28.K28Q043.datum242 hm1) ⟨34859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum243 (mem174 Elkies28.K28Q043.datum243 hm2) ⟨34860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139463

namespace Row139464
local instance : Fact (Nat.Prime 414109) := ⟨Elkies28.K28Q043.datum246.prime⟩
noncomputable def split : SplitData 414109 where
  t0 := Elkies28.K28Q043.datum246.translatedRoot
  t1 := Elkies28.K28Q043.datum247.translatedRoot
  t2 := Elkies28.K28Q043.datum248.translatedRoot
  exponent := Elkies28.K28Q043.datum246.exponent
  root0 := Elkies28.K28Q043.datum246.root
  root1 := Elkies28.K28Q043.datum247.root
  root2 := Elkies28.K28Q043.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34863, by decide⟩ ⟨34864, by decide⟩ ⟨34865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139464) = [(34863, 2), (34864, 2), (34865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum246 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum247 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum248 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum246 (mem174 Elkies28.K28Q043.datum246 hm0) ⟨34863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum247 (mem174 Elkies28.K28Q043.datum247 hm1) ⟨34864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum248 (mem174 Elkies28.K28Q043.datum248 hm2) ⟨34865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139464

namespace Row139465
local instance : Fact (Nat.Prime 414157) := ⟨Elkies28.K28Q043.datum250.prime⟩
noncomputable def split : SplitData 414157 where
  t0 := Elkies28.K28Q043.datum250.translatedRoot
  t1 := Elkies28.K28Q043.datum251.translatedRoot
  t2 := Elkies28.K28Q043.datum252.translatedRoot
  exponent := Elkies28.K28Q043.datum250.exponent
  root0 := Elkies28.K28Q043.datum250.root
  root1 := Elkies28.K28Q043.datum251.root
  root2 := Elkies28.K28Q043.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34867, by decide⟩ ⟨34868, by decide⟩ ⟨34869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139465) = [(34867, 2), (34868, 2), (34869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum250 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum251 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum252 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum250 (mem174 Elkies28.K28Q043.datum250 hm0) ⟨34867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum251 (mem174 Elkies28.K28Q043.datum251 hm1) ⟨34868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum252 (mem174 Elkies28.K28Q043.datum252 hm2) ⟨34869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139465

namespace Row139466
local instance : Fact (Nat.Prime 414199) := ⟨Elkies28.K28Q043.datum254.prime⟩
noncomputable def split : SplitData 414199 where
  t0 := Elkies28.K28Q043.datum254.translatedRoot
  t1 := Elkies28.K28Q043.datum255.translatedRoot
  t2 := Elkies28.K28Q043.datum256.translatedRoot
  exponent := Elkies28.K28Q043.datum254.exponent
  root0 := Elkies28.K28Q043.datum254.root
  root1 := Elkies28.K28Q043.datum255.root
  root2 := Elkies28.K28Q043.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34871, by decide⟩ ⟨34872, by decide⟩ ⟨34873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139466) = [(34871, 2), (34872, 2), (34873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum254 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum255 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum256 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum254 (mem174 Elkies28.K28Q043.datum254 hm0) ⟨34871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum255 (mem174 Elkies28.K28Q043.datum255 hm1) ⟨34872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum256 (mem174 Elkies28.K28Q043.datum256 hm2) ⟨34873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139466

namespace Row139467
local instance : Fact (Nat.Prime 414259) := ⟨Elkies28.K28Q043.datum259.prime⟩
noncomputable def split : SplitData 414259 where
  t0 := Elkies28.K28Q043.datum259.translatedRoot
  t1 := Elkies28.K28Q043.datum260.translatedRoot
  t2 := Elkies28.K28Q043.datum261.translatedRoot
  exponent := Elkies28.K28Q043.datum259.exponent
  root0 := Elkies28.K28Q043.datum259.root
  root1 := Elkies28.K28Q043.datum260.root
  root2 := Elkies28.K28Q043.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34876, by decide⟩ ⟨34877, by decide⟩ ⟨34878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139467) = [(34876, 2), (34877, 2), (34878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum259 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum260 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum261 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum259 (mem174 Elkies28.K28Q043.datum259 hm0) ⟨34876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum260 (mem174 Elkies28.K28Q043.datum260 hm1) ⟨34877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum261 (mem174 Elkies28.K28Q043.datum261 hm2) ⟨34878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139467

namespace Row139468
local instance : Fact (Nat.Prime 414487) := ⟨Elkies28.K28Q043.datum273.prime⟩
noncomputable def split : SplitData 414487 where
  t0 := Elkies28.K28Q043.datum273.translatedRoot
  t1 := Elkies28.K28Q043.datum274.translatedRoot
  t2 := Elkies28.K28Q043.datum275.translatedRoot
  exponent := Elkies28.K28Q043.datum273.exponent
  root0 := Elkies28.K28Q043.datum273.root
  root1 := Elkies28.K28Q043.datum274.root
  root2 := Elkies28.K28Q043.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34890, by decide⟩ ⟨34891, by decide⟩ ⟨34892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139468) = [(34890, 2), (34891, 2), (34892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum273 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum274 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum275 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum273 (mem174 Elkies28.K28Q043.datum273 hm0) ⟨34890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum274 (mem174 Elkies28.K28Q043.datum274 hm1) ⟨34891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum275 (mem174 Elkies28.K28Q043.datum275 hm2) ⟨34892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139468

namespace Row139469
local instance : Fact (Nat.Prime 414559) := ⟨Elkies28.K28Q043.datum277.prime⟩
noncomputable def split : SplitData 414559 where
  t0 := Elkies28.K28Q043.datum277.translatedRoot
  t1 := Elkies28.K28Q043.datum278.translatedRoot
  t2 := Elkies28.K28Q043.datum279.translatedRoot
  exponent := Elkies28.K28Q043.datum277.exponent
  root0 := Elkies28.K28Q043.datum277.root
  root1 := Elkies28.K28Q043.datum278.root
  root2 := Elkies28.K28Q043.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34894, by decide⟩ ⟨34895, by decide⟩ ⟨34896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139469) = [(34894, 2), (34895, 2), (34896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum277 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum278 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum279 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum277 (mem174 Elkies28.K28Q043.datum277 hm0) ⟨34894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum278 (mem174 Elkies28.K28Q043.datum278 hm1) ⟨34895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum279 (mem174 Elkies28.K28Q043.datum279 hm2) ⟨34896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139469

namespace Row139470
local instance : Fact (Nat.Prime 414691) := ⟨Elkies28.K28Q043.datum286.prime⟩
noncomputable def split : SplitData 414691 where
  t0 := Elkies28.K28Q043.datum286.translatedRoot
  t1 := Elkies28.K28Q043.datum287.translatedRoot
  t2 := Elkies28.K28Q043.datum288.translatedRoot
  exponent := Elkies28.K28Q043.datum286.exponent
  root0 := Elkies28.K28Q043.datum286.root
  root1 := Elkies28.K28Q043.datum287.root
  root2 := Elkies28.K28Q043.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34903, by decide⟩ ⟨34904, by decide⟩ ⟨34905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139470) = [(34903, 2), (34904, 2), (34905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum286 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum287 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum288 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum286 (mem174 Elkies28.K28Q043.datum286 hm0) ⟨34903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum287 (mem174 Elkies28.K28Q043.datum287 hm1) ⟨34904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum288 (mem174 Elkies28.K28Q043.datum288 hm2) ⟨34905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139470

namespace Row139471
local instance : Fact (Nat.Prime 414721) := ⟨Elkies28.K28Q043.datum292.prime⟩
noncomputable def split : SplitData 414721 where
  t0 := Elkies28.K28Q043.datum292.translatedRoot
  t1 := Elkies28.K28Q043.datum293.translatedRoot
  t2 := Elkies28.K28Q043.datum294.translatedRoot
  exponent := Elkies28.K28Q043.datum292.exponent
  root0 := Elkies28.K28Q043.datum292.root
  root1 := Elkies28.K28Q043.datum293.root
  root2 := Elkies28.K28Q043.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34909, by decide⟩ ⟨34910, by decide⟩ ⟨34911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139471) = [(34909, 2), (34910, 2), (34911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum292 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum293 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum294 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum292 (mem174 Elkies28.K28Q043.datum292 hm0) ⟨34909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum293 (mem174 Elkies28.K28Q043.datum293 hm1) ⟨34910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum294 (mem174 Elkies28.K28Q043.datum294 hm2) ⟨34911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139471

namespace Row139472
local instance : Fact (Nat.Prime 414871) := ⟨Elkies28.K28Q043.datum304.prime⟩
noncomputable def split : SplitData 414871 where
  t0 := Elkies28.K28Q043.datum304.translatedRoot
  t1 := Elkies28.K28Q043.datum305.translatedRoot
  t2 := Elkies28.K28Q043.datum306.translatedRoot
  exponent := Elkies28.K28Q043.datum304.exponent
  root0 := Elkies28.K28Q043.datum304.root
  root1 := Elkies28.K28Q043.datum305.root
  root2 := Elkies28.K28Q043.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34921, by decide⟩ ⟨34922, by decide⟩ ⟨34923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139472) = [(34921, 2), (34922, 2), (34923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum304 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum305 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum306 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum304 (mem174 Elkies28.K28Q043.datum304 hm0) ⟨34921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum305 (mem174 Elkies28.K28Q043.datum305 hm1) ⟨34922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum306 (mem174 Elkies28.K28Q043.datum306 hm2) ⟨34923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139472

namespace Row139473
local instance : Fact (Nat.Prime 415013) := ⟨Elkies28.K28Q043.datum314.prime⟩
noncomputable def split : SplitData 415013 where
  t0 := Elkies28.K28Q043.datum314.translatedRoot
  t1 := Elkies28.K28Q043.datum315.translatedRoot
  t2 := Elkies28.K28Q043.datum316.translatedRoot
  exponent := Elkies28.K28Q043.datum314.exponent
  root0 := Elkies28.K28Q043.datum314.root
  root1 := Elkies28.K28Q043.datum315.root
  root2 := Elkies28.K28Q043.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34931, by decide⟩ ⟨34932, by decide⟩ ⟨34933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139473) = [(34931, 2), (34932, 2), (34933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum314 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum315 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum316 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum314 (mem174 Elkies28.K28Q043.datum314 hm0) ⟨34931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum315 (mem174 Elkies28.K28Q043.datum315 hm1) ⟨34932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum316 (mem174 Elkies28.K28Q043.datum316 hm2) ⟨34933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139473

namespace Row139474
local instance : Fact (Nat.Prime 415031) := ⟨Elkies28.K28Q043.datum317.prime⟩
noncomputable def split : SplitData 415031 where
  t0 := Elkies28.K28Q043.datum317.translatedRoot
  t1 := Elkies28.K28Q043.datum318.translatedRoot
  t2 := Elkies28.K28Q043.datum319.translatedRoot
  exponent := Elkies28.K28Q043.datum317.exponent
  root0 := Elkies28.K28Q043.datum317.root
  root1 := Elkies28.K28Q043.datum318.root
  root2 := Elkies28.K28Q043.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34934, by decide⟩ ⟨34935, by decide⟩ ⟨34936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139474) = [(34934, 2), (34935, 2), (34936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum317 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum318 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum319 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum317 (mem174 Elkies28.K28Q043.datum317 hm0) ⟨34934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum318 (mem174 Elkies28.K28Q043.datum318 hm1) ⟨34935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum319 (mem174 Elkies28.K28Q043.datum319 hm2) ⟨34936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139474

namespace Row139475
local instance : Fact (Nat.Prime 415097) := ⟨Elkies28.K28Q043.datum322.prime⟩
noncomputable def split : SplitData 415097 where
  t0 := Elkies28.K28Q043.datum322.translatedRoot
  t1 := Elkies28.K28Q043.datum323.translatedRoot
  t2 := Elkies28.K28Q043.datum324.translatedRoot
  exponent := Elkies28.K28Q043.datum322.exponent
  root0 := Elkies28.K28Q043.datum322.root
  root1 := Elkies28.K28Q043.datum323.root
  root2 := Elkies28.K28Q043.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34939, by decide⟩ ⟨34940, by decide⟩ ⟨34941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139475) = [(34939, 2), (34940, 2), (34941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum322 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum323 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum324 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum322 (mem174 Elkies28.K28Q043.datum322 hm0) ⟨34939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum323 (mem174 Elkies28.K28Q043.datum323 hm1) ⟨34940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum324 (mem174 Elkies28.K28Q043.datum324 hm2) ⟨34941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139475

namespace Row139476
local instance : Fact (Nat.Prime 415153) := ⟨Elkies28.K28Q043.datum328.prime⟩
noncomputable def split : SplitData 415153 where
  t0 := Elkies28.K28Q043.datum328.translatedRoot
  t1 := Elkies28.K28Q043.datum329.translatedRoot
  t2 := Elkies28.K28Q043.datum330.translatedRoot
  exponent := Elkies28.K28Q043.datum328.exponent
  root0 := Elkies28.K28Q043.datum328.root
  root1 := Elkies28.K28Q043.datum329.root
  root2 := Elkies28.K28Q043.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34945, by decide⟩ ⟨34946, by decide⟩ ⟨34947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139476) = [(34945, 2), (34946, 2), (34947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum328 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum329 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum330 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum328 (mem174 Elkies28.K28Q043.datum328 hm0) ⟨34945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum329 (mem174 Elkies28.K28Q043.datum329 hm1) ⟨34946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum330 (mem174 Elkies28.K28Q043.datum330 hm2) ⟨34947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139476

namespace Row139477
local instance : Fact (Nat.Prime 415187) := ⟨Elkies28.K28Q043.datum331.prime⟩
noncomputable def split : SplitData 415187 where
  t0 := Elkies28.K28Q043.datum331.translatedRoot
  t1 := Elkies28.K28Q043.datum332.translatedRoot
  t2 := Elkies28.K28Q043.datum333.translatedRoot
  exponent := Elkies28.K28Q043.datum331.exponent
  root0 := Elkies28.K28Q043.datum331.root
  root1 := Elkies28.K28Q043.datum332.root
  root2 := Elkies28.K28Q043.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34948, by decide⟩ ⟨34949, by decide⟩ ⟨34950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139477) = [(34948, 2), (34949, 2), (34950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum331 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum332 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum333 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum331 (mem174 Elkies28.K28Q043.datum331 hm0) ⟨34948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum332 (mem174 Elkies28.K28Q043.datum332 hm1) ⟨34949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum333 (mem174 Elkies28.K28Q043.datum333 hm2) ⟨34950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139477

namespace Row139478
local instance : Fact (Nat.Prime 415201) := ⟨Elkies28.K28Q043.datum334.prime⟩
noncomputable def split : SplitData 415201 where
  t0 := Elkies28.K28Q043.datum334.translatedRoot
  t1 := Elkies28.K28Q043.datum335.translatedRoot
  t2 := Elkies28.K28Q043.datum336.translatedRoot
  exponent := Elkies28.K28Q043.datum334.exponent
  root0 := Elkies28.K28Q043.datum334.root
  root1 := Elkies28.K28Q043.datum335.root
  root2 := Elkies28.K28Q043.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34951, by decide⟩ ⟨34952, by decide⟩ ⟨34953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139478) = [(34951, 2), (34952, 2), (34953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum334 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum335 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum336 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum334 (mem174 Elkies28.K28Q043.datum334 hm0) ⟨34951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum335 (mem174 Elkies28.K28Q043.datum335 hm1) ⟨34952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum336 (mem174 Elkies28.K28Q043.datum336 hm2) ⟨34953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139478

namespace Row139479
local instance : Fact (Nat.Prime 415273) := ⟨Elkies28.K28Q043.datum338.prime⟩
noncomputable def split : SplitData 415273 where
  t0 := Elkies28.K28Q043.datum338.translatedRoot
  t1 := Elkies28.K28Q043.datum339.translatedRoot
  t2 := Elkies28.K28Q043.datum340.translatedRoot
  exponent := Elkies28.K28Q043.datum338.exponent
  root0 := Elkies28.K28Q043.datum338.root
  root1 := Elkies28.K28Q043.datum339.root
  root2 := Elkies28.K28Q043.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34955, by decide⟩ ⟨34956, by decide⟩ ⟨34957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139479) = [(34955, 2), (34956, 2), (34957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum338 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum339 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum340 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum338 (mem174 Elkies28.K28Q043.datum338 hm0) ⟨34955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum339 (mem174 Elkies28.K28Q043.datum339 hm1) ⟨34956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum340 (mem174 Elkies28.K28Q043.datum340 hm2) ⟨34957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139479

namespace Row139480
local instance : Fact (Nat.Prime 415409) := ⟨Elkies28.K28Q043.datum342.prime⟩
noncomputable def split : SplitData 415409 where
  t0 := Elkies28.K28Q043.datum342.translatedRoot
  t1 := Elkies28.K28Q043.datum343.translatedRoot
  t2 := Elkies28.K28Q043.datum344.translatedRoot
  exponent := Elkies28.K28Q043.datum342.exponent
  root0 := Elkies28.K28Q043.datum342.root
  root1 := Elkies28.K28Q043.datum343.root
  root2 := Elkies28.K28Q043.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34959, by decide⟩ ⟨34960, by decide⟩ ⟨34961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139480) = [(34959, 2), (34960, 2), (34961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum342 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum343 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum344 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum342 (mem174 Elkies28.K28Q043.datum342 hm0) ⟨34959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum343 (mem174 Elkies28.K28Q043.datum343 hm1) ⟨34960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum344 (mem174 Elkies28.K28Q043.datum344 hm2) ⟨34961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139480

namespace Row139481
local instance : Fact (Nat.Prime 415523) := ⟨Elkies28.K28Q043.datum352.prime⟩
noncomputable def split : SplitData 415523 where
  t0 := Elkies28.K28Q043.datum352.translatedRoot
  t1 := Elkies28.K28Q043.datum353.translatedRoot
  t2 := Elkies28.K28Q043.datum354.translatedRoot
  exponent := Elkies28.K28Q043.datum352.exponent
  root0 := Elkies28.K28Q043.datum352.root
  root1 := Elkies28.K28Q043.datum353.root
  root2 := Elkies28.K28Q043.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34969, by decide⟩ ⟨34970, by decide⟩ ⟨34971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139481) = [(34969, 2), (34970, 2), (34971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum352 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum353 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum354 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum352 (mem174 Elkies28.K28Q043.datum352 hm0) ⟨34969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum353 (mem174 Elkies28.K28Q043.datum353 hm1) ⟨34970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum354 (mem174 Elkies28.K28Q043.datum354 hm2) ⟨34971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139481

namespace Row139482
local instance : Fact (Nat.Prime 415553) := ⟨Elkies28.K28Q043.datum355.prime⟩
noncomputable def split : SplitData 415553 where
  t0 := Elkies28.K28Q043.datum355.translatedRoot
  t1 := Elkies28.K28Q043.datum356.translatedRoot
  t2 := Elkies28.K28Q043.datum357.translatedRoot
  exponent := Elkies28.K28Q043.datum355.exponent
  root0 := Elkies28.K28Q043.datum355.root
  root1 := Elkies28.K28Q043.datum356.root
  root2 := Elkies28.K28Q043.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34972, by decide⟩ ⟨34973, by decide⟩ ⟨34974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139482) = [(34972, 2), (34973, 2), (34974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum355 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum356 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum357 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum355 (mem174 Elkies28.K28Q043.datum355 hm0) ⟨34972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum356 (mem174 Elkies28.K28Q043.datum356 hm1) ⟨34973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum357 (mem174 Elkies28.K28Q043.datum357 hm2) ⟨34974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139482

namespace Row139483
local instance : Fact (Nat.Prime 415559) := ⟨Elkies28.K28Q043.datum358.prime⟩
noncomputable def split : SplitData 415559 where
  t0 := Elkies28.K28Q043.datum358.translatedRoot
  t1 := Elkies28.K28Q043.datum359.translatedRoot
  t2 := Elkies28.K28Q043.datum360.translatedRoot
  exponent := Elkies28.K28Q043.datum358.exponent
  root0 := Elkies28.K28Q043.datum358.root
  root1 := Elkies28.K28Q043.datum359.root
  root2 := Elkies28.K28Q043.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34975, by decide⟩ ⟨34976, by decide⟩ ⟨34977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139483) = [(34975, 2), (34976, 2), (34977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum358 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum359 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum360 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum358 (mem174 Elkies28.K28Q043.datum358 hm0) ⟨34975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum359 (mem174 Elkies28.K28Q043.datum359 hm1) ⟨34976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum360 (mem174 Elkies28.K28Q043.datum360 hm2) ⟨34977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139483

namespace Row139484
local instance : Fact (Nat.Prime 415567) := ⟨Elkies28.K28Q043.datum361.prime⟩
noncomputable def split : SplitData 415567 where
  t0 := Elkies28.K28Q043.datum361.translatedRoot
  t1 := Elkies28.K28Q043.datum362.translatedRoot
  t2 := Elkies28.K28Q043.datum363.translatedRoot
  exponent := Elkies28.K28Q043.datum361.exponent
  root0 := Elkies28.K28Q043.datum361.root
  root1 := Elkies28.K28Q043.datum362.root
  root2 := Elkies28.K28Q043.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34978, by decide⟩ ⟨34979, by decide⟩ ⟨34980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139484) = [(34978, 2), (34979, 2), (34980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum361 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum362 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum363 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum361 (mem174 Elkies28.K28Q043.datum361 hm0) ⟨34978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum362 (mem174 Elkies28.K28Q043.datum362 hm1) ⟨34979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum363 (mem174 Elkies28.K28Q043.datum363 hm2) ⟨34980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139484

namespace Row139485
local instance : Fact (Nat.Prime 415609) := ⟨Elkies28.K28Q043.datum366.prime⟩
noncomputable def split : SplitData 415609 where
  t0 := Elkies28.K28Q043.datum366.translatedRoot
  t1 := Elkies28.K28Q043.datum367.translatedRoot
  t2 := Elkies28.K28Q043.datum368.translatedRoot
  exponent := Elkies28.K28Q043.datum366.exponent
  root0 := Elkies28.K28Q043.datum366.root
  root1 := Elkies28.K28Q043.datum367.root
  root2 := Elkies28.K28Q043.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34983, by decide⟩ ⟨34984, by decide⟩ ⟨34985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139485) = [(34983, 2), (34984, 2), (34985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum366 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum367 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum368 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum366 (mem174 Elkies28.K28Q043.datum366 hm0) ⟨34983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum367 (mem174 Elkies28.K28Q043.datum367 hm1) ⟨34984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum368 (mem174 Elkies28.K28Q043.datum368 hm2) ⟨34985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139485

namespace Row139486
local instance : Fact (Nat.Prime 415631) := ⟨Elkies28.K28Q043.datum370.prime⟩
noncomputable def split : SplitData 415631 where
  t0 := Elkies28.K28Q043.datum370.translatedRoot
  t1 := Elkies28.K28Q043.datum371.translatedRoot
  t2 := Elkies28.K28Q043.datum372.translatedRoot
  exponent := Elkies28.K28Q043.datum370.exponent
  root0 := Elkies28.K28Q043.datum370.root
  root1 := Elkies28.K28Q043.datum371.root
  root2 := Elkies28.K28Q043.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34987, by decide⟩ ⟨34988, by decide⟩ ⟨34989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139486) = [(34987, 2), (34988, 2), (34989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum370 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum371 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum372 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum370 (mem174 Elkies28.K28Q043.datum370 hm0) ⟨34987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum371 (mem174 Elkies28.K28Q043.datum371 hm1) ⟨34988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum372 (mem174 Elkies28.K28Q043.datum372 hm2) ⟨34989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139486

namespace Row139487
local instance : Fact (Nat.Prime 415787) := ⟨Elkies28.K28Q043.datum382.prime⟩
noncomputable def split : SplitData 415787 where
  t0 := Elkies28.K28Q043.datum382.translatedRoot
  t1 := Elkies28.K28Q043.datum383.translatedRoot
  t2 := Elkies28.K28Q043.datum384.translatedRoot
  exponent := Elkies28.K28Q043.datum382.exponent
  root0 := Elkies28.K28Q043.datum382.root
  root1 := Elkies28.K28Q043.datum383.root
  root2 := Elkies28.K28Q043.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34999, by decide⟩ ⟨35000, by decide⟩ ⟨35001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139487) = [(34999, 2), (35000, 2), (35001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum382 ∈ Elkies28.K28C174.rawData := by simp [Elkies28.K28C174.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum383 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum384 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum382 (mem174 Elkies28.K28Q043.datum382 hm0) ⟨34999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum383 (mem175 Elkies28.K28Q043.datum383 hm1) ⟨35000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum384 (mem175 Elkies28.K28Q043.datum384 hm2) ⟨35001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139487

namespace Row139488
local instance : Fact (Nat.Prime 415799) := ⟨Elkies28.K28Q043.datum385.prime⟩
noncomputable def split : SplitData 415799 where
  t0 := Elkies28.K28Q043.datum385.translatedRoot
  t1 := Elkies28.K28Q043.datum386.translatedRoot
  t2 := Elkies28.K28Q043.datum387.translatedRoot
  exponent := Elkies28.K28Q043.datum385.exponent
  root0 := Elkies28.K28Q043.datum385.root
  root1 := Elkies28.K28Q043.datum386.root
  root2 := Elkies28.K28Q043.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35002, by decide⟩ ⟨35003, by decide⟩ ⟨35004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139488) = [(35002, 2), (35003, 2), (35004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum385 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum386 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum387 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum385 (mem175 Elkies28.K28Q043.datum385 hm0) ⟨35002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum386 (mem175 Elkies28.K28Q043.datum386 hm1) ⟨35003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum387 (mem175 Elkies28.K28Q043.datum387 hm2) ⟨35004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139488

namespace Row139489
local instance : Fact (Nat.Prime 415823) := ⟨Elkies28.K28Q043.datum389.prime⟩
noncomputable def split : SplitData 415823 where
  t0 := Elkies28.K28Q043.datum389.translatedRoot
  t1 := Elkies28.K28Q043.datum390.translatedRoot
  t2 := Elkies28.K28Q043.datum391.translatedRoot
  exponent := Elkies28.K28Q043.datum389.exponent
  root0 := Elkies28.K28Q043.datum389.root
  root1 := Elkies28.K28Q043.datum390.root
  root2 := Elkies28.K28Q043.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35006, by decide⟩ ⟨35007, by decide⟩ ⟨35008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139489) = [(35006, 2), (35007, 2), (35008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum389 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum390 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum391 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum389 (mem175 Elkies28.K28Q043.datum389 hm0) ⟨35006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum390 (mem175 Elkies28.K28Q043.datum390 hm1) ⟨35007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum391 (mem175 Elkies28.K28Q043.datum391 hm2) ⟨35008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139489

namespace Row139490
local instance : Fact (Nat.Prime 415979) := ⟨Elkies28.K28Q043.datum396.prime⟩
noncomputable def split : SplitData 415979 where
  t0 := Elkies28.K28Q043.datum396.translatedRoot
  t1 := Elkies28.K28Q043.datum397.translatedRoot
  t2 := Elkies28.K28Q043.datum398.translatedRoot
  exponent := Elkies28.K28Q043.datum396.exponent
  root0 := Elkies28.K28Q043.datum396.root
  root1 := Elkies28.K28Q043.datum397.root
  root2 := Elkies28.K28Q043.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35013, by decide⟩ ⟨35014, by decide⟩ ⟨35015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139490) = [(35013, 2), (35014, 2), (35015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum396 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum397 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum398 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum396 (mem175 Elkies28.K28Q043.datum396 hm0) ⟨35013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum397 (mem175 Elkies28.K28Q043.datum397 hm1) ⟨35014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum398 (mem175 Elkies28.K28Q043.datum398 hm2) ⟨35015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139490

namespace Row139491
local instance : Fact (Nat.Prime 416149) := ⟨Elkies28.K28Q044.datum003.prime⟩
noncomputable def split : SplitData 416149 where
  t0 := Elkies28.K28Q044.datum003.translatedRoot
  t1 := Elkies28.K28Q044.datum004.translatedRoot
  t2 := Elkies28.K28Q044.datum005.translatedRoot
  exponent := Elkies28.K28Q044.datum003.exponent
  root0 := Elkies28.K28Q044.datum003.root
  root1 := Elkies28.K28Q044.datum004.root
  root2 := Elkies28.K28Q044.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35020, by decide⟩ ⟨35021, by decide⟩ ⟨35022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139491) = [(35020, 2), (35021, 2), (35022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum003 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum004 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum005 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum003 (mem175 Elkies28.K28Q044.datum003 hm0) ⟨35020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum004 (mem175 Elkies28.K28Q044.datum004 hm1) ⟨35021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum005 (mem175 Elkies28.K28Q044.datum005 hm2) ⟨35022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139491

namespace Row139492
local instance : Fact (Nat.Prime 416167) := ⟨Elkies28.K28Q044.datum007.prime⟩
noncomputable def split : SplitData 416167 where
  t0 := Elkies28.K28Q044.datum007.translatedRoot
  t1 := Elkies28.K28Q044.datum008.translatedRoot
  t2 := Elkies28.K28Q044.datum009.translatedRoot
  exponent := Elkies28.K28Q044.datum007.exponent
  root0 := Elkies28.K28Q044.datum007.root
  root1 := Elkies28.K28Q044.datum008.root
  root2 := Elkies28.K28Q044.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35024, by decide⟩ ⟨35025, by decide⟩ ⟨35026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139492) = [(35024, 2), (35025, 2), (35026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum007 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum008 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum009 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum007 (mem175 Elkies28.K28Q044.datum007 hm0) ⟨35024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum008 (mem175 Elkies28.K28Q044.datum008 hm1) ⟨35025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum009 (mem175 Elkies28.K28Q044.datum009 hm2) ⟨35026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139492

namespace Row139493
local instance : Fact (Nat.Prime 416201) := ⟨Elkies28.K28Q044.datum010.prime⟩
noncomputable def split : SplitData 416201 where
  t0 := Elkies28.K28Q044.datum010.translatedRoot
  t1 := Elkies28.K28Q044.datum011.translatedRoot
  t2 := Elkies28.K28Q044.datum012.translatedRoot
  exponent := Elkies28.K28Q044.datum010.exponent
  root0 := Elkies28.K28Q044.datum010.root
  root1 := Elkies28.K28Q044.datum011.root
  root2 := Elkies28.K28Q044.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35027, by decide⟩ ⟨35028, by decide⟩ ⟨35029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139493) = [(35027, 2), (35028, 2), (35029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum010 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum011 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum012 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum010 (mem175 Elkies28.K28Q044.datum010 hm0) ⟨35027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum011 (mem175 Elkies28.K28Q044.datum011 hm1) ⟨35028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum012 (mem175 Elkies28.K28Q044.datum012 hm2) ⟨35029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139493

namespace Row139494
local instance : Fact (Nat.Prime 416291) := ⟨Elkies28.K28Q044.datum016.prime⟩
noncomputable def split : SplitData 416291 where
  t0 := Elkies28.K28Q044.datum016.translatedRoot
  t1 := Elkies28.K28Q044.datum017.translatedRoot
  t2 := Elkies28.K28Q044.datum018.translatedRoot
  exponent := Elkies28.K28Q044.datum016.exponent
  root0 := Elkies28.K28Q044.datum016.root
  root1 := Elkies28.K28Q044.datum017.root
  root2 := Elkies28.K28Q044.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35033, by decide⟩ ⟨35034, by decide⟩ ⟨35035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139494) = [(35033, 2), (35034, 2), (35035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum016 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum017 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum018 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum016 (mem175 Elkies28.K28Q044.datum016 hm0) ⟨35033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum017 (mem175 Elkies28.K28Q044.datum017 hm1) ⟨35034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum018 (mem175 Elkies28.K28Q044.datum018 hm2) ⟨35035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139494

namespace Row139495
local instance : Fact (Nat.Prime 416393) := ⟨Elkies28.K28Q044.datum021.prime⟩
noncomputable def split : SplitData 416393 where
  t0 := Elkies28.K28Q044.datum021.translatedRoot
  t1 := Elkies28.K28Q044.datum022.translatedRoot
  t2 := Elkies28.K28Q044.datum023.translatedRoot
  exponent := Elkies28.K28Q044.datum021.exponent
  root0 := Elkies28.K28Q044.datum021.root
  root1 := Elkies28.K28Q044.datum022.root
  root2 := Elkies28.K28Q044.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35038, by decide⟩ ⟨35039, by decide⟩ ⟨35040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139495) = [(35038, 2), (35039, 2), (35040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum021 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum022 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum023 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum021 (mem175 Elkies28.K28Q044.datum021 hm0) ⟨35038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum022 (mem175 Elkies28.K28Q044.datum022 hm1) ⟨35039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum023 (mem175 Elkies28.K28Q044.datum023 hm2) ⟨35040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139495

namespace Row139496
local instance : Fact (Nat.Prime 416501) := ⟨Elkies28.K28Q044.datum033.prime⟩
noncomputable def split : SplitData 416501 where
  t0 := Elkies28.K28Q044.datum033.translatedRoot
  t1 := Elkies28.K28Q044.datum034.translatedRoot
  t2 := Elkies28.K28Q044.datum035.translatedRoot
  exponent := Elkies28.K28Q044.datum033.exponent
  root0 := Elkies28.K28Q044.datum033.root
  root1 := Elkies28.K28Q044.datum034.root
  root2 := Elkies28.K28Q044.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35050, by decide⟩ ⟨35051, by decide⟩ ⟨35052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139496) = [(35050, 2), (35051, 2), (35052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum033 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum034 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum035 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum033 (mem175 Elkies28.K28Q044.datum033 hm0) ⟨35050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum034 (mem175 Elkies28.K28Q044.datum034 hm1) ⟨35051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum035 (mem175 Elkies28.K28Q044.datum035 hm2) ⟨35052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139496

namespace Row139497
local instance : Fact (Nat.Prime 416503) := ⟨Elkies28.K28Q044.datum036.prime⟩
noncomputable def split : SplitData 416503 where
  t0 := Elkies28.K28Q044.datum036.translatedRoot
  t1 := Elkies28.K28Q044.datum037.translatedRoot
  t2 := Elkies28.K28Q044.datum038.translatedRoot
  exponent := Elkies28.K28Q044.datum036.exponent
  root0 := Elkies28.K28Q044.datum036.root
  root1 := Elkies28.K28Q044.datum037.root
  root2 := Elkies28.K28Q044.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35053, by decide⟩ ⟨35054, by decide⟩ ⟨35055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139497) = [(35053, 2), (35054, 2), (35055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum036 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum037 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum038 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum036 (mem175 Elkies28.K28Q044.datum036 hm0) ⟨35053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum037 (mem175 Elkies28.K28Q044.datum037 hm1) ⟨35054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum038 (mem175 Elkies28.K28Q044.datum038 hm2) ⟨35055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139497

namespace Row139498
local instance : Fact (Nat.Prime 416531) := ⟨Elkies28.K28Q044.datum039.prime⟩
noncomputable def split : SplitData 416531 where
  t0 := Elkies28.K28Q044.datum039.translatedRoot
  t1 := Elkies28.K28Q044.datum040.translatedRoot
  t2 := Elkies28.K28Q044.datum041.translatedRoot
  exponent := Elkies28.K28Q044.datum039.exponent
  root0 := Elkies28.K28Q044.datum039.root
  root1 := Elkies28.K28Q044.datum040.root
  root2 := Elkies28.K28Q044.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35056, by decide⟩ ⟨35057, by decide⟩ ⟨35058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139498) = [(35056, 2), (35057, 2), (35058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum039 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum040 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum041 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum039 (mem175 Elkies28.K28Q044.datum039 hm0) ⟨35056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum040 (mem175 Elkies28.K28Q044.datum040 hm1) ⟨35057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum041 (mem175 Elkies28.K28Q044.datum041 hm2) ⟨35058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139498

namespace Row139499
local instance : Fact (Nat.Prime 416677) := ⟨Elkies28.K28Q044.datum048.prime⟩
noncomputable def split : SplitData 416677 where
  t0 := Elkies28.K28Q044.datum048.translatedRoot
  t1 := Elkies28.K28Q044.datum049.translatedRoot
  t2 := Elkies28.K28Q044.datum050.translatedRoot
  exponent := Elkies28.K28Q044.datum048.exponent
  root0 := Elkies28.K28Q044.datum048.root
  root1 := Elkies28.K28Q044.datum049.root
  root2 := Elkies28.K28Q044.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35065, by decide⟩ ⟨35066, by decide⟩ ⟨35067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139499) = [(35065, 2), (35066, 2), (35067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum048 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum049 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum050 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum048 (mem175 Elkies28.K28Q044.datum048 hm0) ⟨35065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum049 (mem175 Elkies28.K28Q044.datum049 hm1) ⟨35066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum050 (mem175 Elkies28.K28Q044.datum050 hm2) ⟨35067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139499

namespace Row139500
local instance : Fact (Nat.Prime 416821) := ⟨Elkies28.K28Q044.datum053.prime⟩
noncomputable def split : SplitData 416821 where
  t0 := Elkies28.K28Q044.datum053.translatedRoot
  t1 := Elkies28.K28Q044.datum054.translatedRoot
  t2 := Elkies28.K28Q044.datum055.translatedRoot
  exponent := Elkies28.K28Q044.datum053.exponent
  root0 := Elkies28.K28Q044.datum053.root
  root1 := Elkies28.K28Q044.datum054.root
  root2 := Elkies28.K28Q044.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35070, by decide⟩ ⟨35071, by decide⟩ ⟨35072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139500) = [(35070, 2), (35071, 2), (35072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum053 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum054 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum055 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum053 (mem175 Elkies28.K28Q044.datum053 hm0) ⟨35070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum054 (mem175 Elkies28.K28Q044.datum054 hm1) ⟨35071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum055 (mem175 Elkies28.K28Q044.datum055 hm2) ⟨35072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139500

namespace Row139501
local instance : Fact (Nat.Prime 416833) := ⟨Elkies28.K28Q044.datum056.prime⟩
noncomputable def split : SplitData 416833 where
  t0 := Elkies28.K28Q044.datum056.translatedRoot
  t1 := Elkies28.K28Q044.datum057.translatedRoot
  t2 := Elkies28.K28Q044.datum058.translatedRoot
  exponent := Elkies28.K28Q044.datum056.exponent
  root0 := Elkies28.K28Q044.datum056.root
  root1 := Elkies28.K28Q044.datum057.root
  root2 := Elkies28.K28Q044.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35073, by decide⟩ ⟨35074, by decide⟩ ⟨35075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139501) = [(35073, 2), (35074, 2), (35075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum056 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum057 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum058 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum056 (mem175 Elkies28.K28Q044.datum056 hm0) ⟨35073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum057 (mem175 Elkies28.K28Q044.datum057 hm1) ⟨35074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum058 (mem175 Elkies28.K28Q044.datum058 hm2) ⟨35075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139501

namespace Row139502
local instance : Fact (Nat.Prime 417019) := ⟨Elkies28.K28Q044.datum067.prime⟩
noncomputable def split : SplitData 417019 where
  t0 := Elkies28.K28Q044.datum067.translatedRoot
  t1 := Elkies28.K28Q044.datum068.translatedRoot
  t2 := Elkies28.K28Q044.datum069.translatedRoot
  exponent := Elkies28.K28Q044.datum067.exponent
  root0 := Elkies28.K28Q044.datum067.root
  root1 := Elkies28.K28Q044.datum068.root
  root2 := Elkies28.K28Q044.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35084, by decide⟩ ⟨35085, by decide⟩ ⟨35086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139502) = [(35084, 2), (35085, 2), (35086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum067 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum068 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum069 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum067 (mem175 Elkies28.K28Q044.datum067 hm0) ⟨35084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum068 (mem175 Elkies28.K28Q044.datum068 hm1) ⟨35085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum069 (mem175 Elkies28.K28Q044.datum069 hm2) ⟨35086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139502

namespace Row139503
local instance : Fact (Nat.Prime 417037) := ⟨Elkies28.K28Q044.datum070.prime⟩
noncomputable def split : SplitData 417037 where
  t0 := Elkies28.K28Q044.datum070.translatedRoot
  t1 := Elkies28.K28Q044.datum071.translatedRoot
  t2 := Elkies28.K28Q044.datum072.translatedRoot
  exponent := Elkies28.K28Q044.datum070.exponent
  root0 := Elkies28.K28Q044.datum070.root
  root1 := Elkies28.K28Q044.datum071.root
  root2 := Elkies28.K28Q044.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35087, by decide⟩ ⟨35088, by decide⟩ ⟨35089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139503) = [(35087, 2), (35088, 2), (35089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum070 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum071 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum072 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum070 (mem175 Elkies28.K28Q044.datum070 hm0) ⟨35087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum071 (mem175 Elkies28.K28Q044.datum071 hm1) ⟨35088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum072 (mem175 Elkies28.K28Q044.datum072 hm2) ⟨35089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139503

namespace Row139504
local instance : Fact (Nat.Prime 417127) := ⟨Elkies28.K28Q044.datum076.prime⟩
noncomputable def split : SplitData 417127 where
  t0 := Elkies28.K28Q044.datum076.translatedRoot
  t1 := Elkies28.K28Q044.datum077.translatedRoot
  t2 := Elkies28.K28Q044.datum078.translatedRoot
  exponent := Elkies28.K28Q044.datum076.exponent
  root0 := Elkies28.K28Q044.datum076.root
  root1 := Elkies28.K28Q044.datum077.root
  root2 := Elkies28.K28Q044.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35093, by decide⟩ ⟨35094, by decide⟩ ⟨35095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139504) = [(35093, 2), (35094, 2), (35095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum076 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum077 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum078 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum076 (mem175 Elkies28.K28Q044.datum076 hm0) ⟨35093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum077 (mem175 Elkies28.K28Q044.datum077 hm1) ⟨35094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum078 (mem175 Elkies28.K28Q044.datum078 hm2) ⟨35095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139504

namespace Row139505
local instance : Fact (Nat.Prime 417169) := ⟨Elkies28.K28Q044.datum079.prime⟩
noncomputable def split : SplitData 417169 where
  t0 := Elkies28.K28Q044.datum079.translatedRoot
  t1 := Elkies28.K28Q044.datum080.translatedRoot
  t2 := Elkies28.K28Q044.datum081.translatedRoot
  exponent := Elkies28.K28Q044.datum079.exponent
  root0 := Elkies28.K28Q044.datum079.root
  root1 := Elkies28.K28Q044.datum080.root
  root2 := Elkies28.K28Q044.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35096, by decide⟩ ⟨35097, by decide⟩ ⟨35098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139505) = [(35096, 2), (35097, 2), (35098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum079 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum080 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum081 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum079 (mem175 Elkies28.K28Q044.datum079 hm0) ⟨35096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum080 (mem175 Elkies28.K28Q044.datum080 hm1) ⟨35097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum081 (mem175 Elkies28.K28Q044.datum081 hm2) ⟨35098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139505

namespace Row139506
local instance : Fact (Nat.Prime 417283) := ⟨Elkies28.K28Q044.datum088.prime⟩
noncomputable def split : SplitData 417283 where
  t0 := Elkies28.K28Q044.datum088.translatedRoot
  t1 := Elkies28.K28Q044.datum089.translatedRoot
  t2 := Elkies28.K28Q044.datum090.translatedRoot
  exponent := Elkies28.K28Q044.datum088.exponent
  root0 := Elkies28.K28Q044.datum088.root
  root1 := Elkies28.K28Q044.datum089.root
  root2 := Elkies28.K28Q044.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35105, by decide⟩ ⟨35106, by decide⟩ ⟨35107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139506) = [(35105, 2), (35106, 2), (35107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum088 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum089 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum090 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum088 (mem175 Elkies28.K28Q044.datum088 hm0) ⟨35105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum089 (mem175 Elkies28.K28Q044.datum089 hm1) ⟨35106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum090 (mem175 Elkies28.K28Q044.datum090 hm2) ⟨35107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139506

namespace Row139507
local instance : Fact (Nat.Prime 417293) := ⟨Elkies28.K28Q044.datum091.prime⟩
noncomputable def split : SplitData 417293 where
  t0 := Elkies28.K28Q044.datum091.translatedRoot
  t1 := Elkies28.K28Q044.datum092.translatedRoot
  t2 := Elkies28.K28Q044.datum093.translatedRoot
  exponent := Elkies28.K28Q044.datum091.exponent
  root0 := Elkies28.K28Q044.datum091.root
  root1 := Elkies28.K28Q044.datum092.root
  root2 := Elkies28.K28Q044.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35108, by decide⟩ ⟨35109, by decide⟩ ⟨35110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139507) = [(35108, 2), (35109, 2), (35110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum091 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum092 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum093 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum091 (mem175 Elkies28.K28Q044.datum091 hm0) ⟨35108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum092 (mem175 Elkies28.K28Q044.datum092 hm1) ⟨35109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum093 (mem175 Elkies28.K28Q044.datum093 hm2) ⟨35110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139507

namespace Row139508
local instance : Fact (Nat.Prime 417331) := ⟨Elkies28.K28Q044.datum096.prime⟩
noncomputable def split : SplitData 417331 where
  t0 := Elkies28.K28Q044.datum096.translatedRoot
  t1 := Elkies28.K28Q044.datum097.translatedRoot
  t2 := Elkies28.K28Q044.datum098.translatedRoot
  exponent := Elkies28.K28Q044.datum096.exponent
  root0 := Elkies28.K28Q044.datum096.root
  root1 := Elkies28.K28Q044.datum097.root
  root2 := Elkies28.K28Q044.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35113, by decide⟩ ⟨35114, by decide⟩ ⟨35115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139508) = [(35113, 2), (35114, 2), (35115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum096 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum097 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum098 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum096 (mem175 Elkies28.K28Q044.datum096 hm0) ⟨35113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum097 (mem175 Elkies28.K28Q044.datum097 hm1) ⟨35114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum098 (mem175 Elkies28.K28Q044.datum098 hm2) ⟨35115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139508

namespace Row139509
local instance : Fact (Nat.Prime 417751) := ⟨Elkies28.K28Q044.datum123.prime⟩
noncomputable def split : SplitData 417751 where
  t0 := Elkies28.K28Q044.datum123.translatedRoot
  t1 := Elkies28.K28Q044.datum124.translatedRoot
  t2 := Elkies28.K28Q044.datum125.translatedRoot
  exponent := Elkies28.K28Q044.datum123.exponent
  root0 := Elkies28.K28Q044.datum123.root
  root1 := Elkies28.K28Q044.datum124.root
  root2 := Elkies28.K28Q044.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35140, by decide⟩ ⟨35141, by decide⟩ ⟨35142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139509) = [(35140, 2), (35141, 2), (35142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum123 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum124 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum125 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum123 (mem175 Elkies28.K28Q044.datum123 hm0) ⟨35140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum124 (mem175 Elkies28.K28Q044.datum124 hm1) ⟨35141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum125 (mem175 Elkies28.K28Q044.datum125 hm2) ⟨35142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139509

namespace Row139510
local instance : Fact (Nat.Prime 417793) := ⟨Elkies28.K28Q044.datum127.prime⟩
noncomputable def split : SplitData 417793 where
  t0 := Elkies28.K28Q044.datum127.translatedRoot
  t1 := Elkies28.K28Q044.datum128.translatedRoot
  t2 := Elkies28.K28Q044.datum129.translatedRoot
  exponent := Elkies28.K28Q044.datum127.exponent
  root0 := Elkies28.K28Q044.datum127.root
  root1 := Elkies28.K28Q044.datum128.root
  root2 := Elkies28.K28Q044.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35144, by decide⟩ ⟨35145, by decide⟩ ⟨35146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139510) = [(35144, 2), (35145, 2), (35146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum127 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum128 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum129 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum127 (mem175 Elkies28.K28Q044.datum127 hm0) ⟨35144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum128 (mem175 Elkies28.K28Q044.datum128 hm1) ⟨35145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum129 (mem175 Elkies28.K28Q044.datum129 hm2) ⟨35146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139510

namespace Row139511
local instance : Fact (Nat.Prime 417953) := ⟨Elkies28.K28Q044.datum138.prime⟩
noncomputable def split : SplitData 417953 where
  t0 := Elkies28.K28Q044.datum138.translatedRoot
  t1 := Elkies28.K28Q044.datum139.translatedRoot
  t2 := Elkies28.K28Q044.datum140.translatedRoot
  exponent := Elkies28.K28Q044.datum138.exponent
  root0 := Elkies28.K28Q044.datum138.root
  root1 := Elkies28.K28Q044.datum139.root
  root2 := Elkies28.K28Q044.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35155, by decide⟩ ⟨35156, by decide⟩ ⟨35157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139511) = [(35155, 2), (35156, 2), (35157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum138 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum139 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum140 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum138 (mem175 Elkies28.K28Q044.datum138 hm0) ⟨35155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum139 (mem175 Elkies28.K28Q044.datum139 hm1) ⟨35156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum140 (mem175 Elkies28.K28Q044.datum140 hm2) ⟨35157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139511

namespace Row139512
local instance : Fact (Nat.Prime 418007) := ⟨Elkies28.K28Q044.datum143.prime⟩
noncomputable def split : SplitData 418007 where
  t0 := Elkies28.K28Q044.datum143.translatedRoot
  t1 := Elkies28.K28Q044.datum144.translatedRoot
  t2 := Elkies28.K28Q044.datum145.translatedRoot
  exponent := Elkies28.K28Q044.datum143.exponent
  root0 := Elkies28.K28Q044.datum143.root
  root1 := Elkies28.K28Q044.datum144.root
  root2 := Elkies28.K28Q044.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35160, by decide⟩ ⟨35161, by decide⟩ ⟨35162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139512) = [(35160, 2), (35161, 2), (35162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum143 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum144 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum145 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum143 (mem175 Elkies28.K28Q044.datum143 hm0) ⟨35160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum144 (mem175 Elkies28.K28Q044.datum144 hm1) ⟨35161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum145 (mem175 Elkies28.K28Q044.datum145 hm2) ⟨35162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139512

namespace Row139513
local instance : Fact (Nat.Prime 418051) := ⟨Elkies28.K28Q044.datum146.prime⟩
noncomputable def split : SplitData 418051 where
  t0 := Elkies28.K28Q044.datum146.translatedRoot
  t1 := Elkies28.K28Q044.datum147.translatedRoot
  t2 := Elkies28.K28Q044.datum148.translatedRoot
  exponent := Elkies28.K28Q044.datum146.exponent
  root0 := Elkies28.K28Q044.datum146.root
  root1 := Elkies28.K28Q044.datum147.root
  root2 := Elkies28.K28Q044.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35163, by decide⟩ ⟨35164, by decide⟩ ⟨35165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139513) = [(35163, 2), (35164, 2), (35165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum146 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum147 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum148 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum146 (mem175 Elkies28.K28Q044.datum146 hm0) ⟨35163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum147 (mem175 Elkies28.K28Q044.datum147 hm1) ⟨35164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum148 (mem175 Elkies28.K28Q044.datum148 hm2) ⟨35165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139513

namespace Row139514
local instance : Fact (Nat.Prime 418087) := ⟨Elkies28.K28Q044.datum152.prime⟩
noncomputable def split : SplitData 418087 where
  t0 := Elkies28.K28Q044.datum152.translatedRoot
  t1 := Elkies28.K28Q044.datum153.translatedRoot
  t2 := Elkies28.K28Q044.datum154.translatedRoot
  exponent := Elkies28.K28Q044.datum152.exponent
  root0 := Elkies28.K28Q044.datum152.root
  root1 := Elkies28.K28Q044.datum153.root
  root2 := Elkies28.K28Q044.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35169, by decide⟩ ⟨35170, by decide⟩ ⟨35171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139514) = [(35169, 2), (35170, 2), (35171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum152 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum153 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum154 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum152 (mem175 Elkies28.K28Q044.datum152 hm0) ⟨35169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum153 (mem175 Elkies28.K28Q044.datum153 hm1) ⟨35170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum154 (mem175 Elkies28.K28Q044.datum154 hm2) ⟨35171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139514

namespace Row139515
local instance : Fact (Nat.Prime 418349) := ⟨Elkies28.K28Q044.datum166.prime⟩
noncomputable def split : SplitData 418349 where
  t0 := Elkies28.K28Q044.datum166.translatedRoot
  t1 := Elkies28.K28Q044.datum167.translatedRoot
  t2 := Elkies28.K28Q044.datum168.translatedRoot
  exponent := Elkies28.K28Q044.datum166.exponent
  root0 := Elkies28.K28Q044.datum166.root
  root1 := Elkies28.K28Q044.datum167.root
  root2 := Elkies28.K28Q044.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35183, by decide⟩ ⟨35184, by decide⟩ ⟨35185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139515) = [(35183, 2), (35184, 2), (35185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum166 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum167 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum168 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum166 (mem175 Elkies28.K28Q044.datum166 hm0) ⟨35183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum167 (mem175 Elkies28.K28Q044.datum167 hm1) ⟨35184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum168 (mem175 Elkies28.K28Q044.datum168 hm2) ⟨35185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139515

namespace Row139516
local instance : Fact (Nat.Prime 418601) := ⟨Elkies28.K28Q044.datum178.prime⟩
noncomputable def split : SplitData 418601 where
  t0 := Elkies28.K28Q044.datum178.translatedRoot
  t1 := Elkies28.K28Q044.datum179.translatedRoot
  t2 := Elkies28.K28Q044.datum180.translatedRoot
  exponent := Elkies28.K28Q044.datum178.exponent
  root0 := Elkies28.K28Q044.datum178.root
  root1 := Elkies28.K28Q044.datum179.root
  root2 := Elkies28.K28Q044.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35195, by decide⟩ ⟨35196, by decide⟩ ⟨35197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139516) = [(35195, 2), (35196, 2), (35197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum178 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum179 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum180 ∈ Elkies28.K28C175.rawData := by simp [Elkies28.K28C175.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum178 (mem175 Elkies28.K28Q044.datum178 hm0) ⟨35195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum179 (mem175 Elkies28.K28Q044.datum179 hm1) ⟨35196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum180 (mem175 Elkies28.K28Q044.datum180 hm2) ⟨35197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139516

namespace Row139517
local instance : Fact (Nat.Prime 418751) := ⟨Elkies28.K28Q044.datum187.prime⟩
noncomputable def split : SplitData 418751 where
  t0 := Elkies28.K28Q044.datum187.translatedRoot
  t1 := Elkies28.K28Q044.datum188.translatedRoot
  t2 := Elkies28.K28Q044.datum189.translatedRoot
  exponent := Elkies28.K28Q044.datum187.exponent
  root0 := Elkies28.K28Q044.datum187.root
  root1 := Elkies28.K28Q044.datum188.root
  root2 := Elkies28.K28Q044.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35204, by decide⟩ ⟨35205, by decide⟩ ⟨35206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139517) = [(35204, 2), (35205, 2), (35206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum187 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum188 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum189 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum187 (mem176 Elkies28.K28Q044.datum187 hm0) ⟨35204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum188 (mem176 Elkies28.K28Q044.datum188 hm1) ⟨35205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum189 (mem176 Elkies28.K28Q044.datum189 hm2) ⟨35206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139517

namespace Row139518
local instance : Fact (Nat.Prime 418813) := ⟨Elkies28.K28Q044.datum192.prime⟩
noncomputable def split : SplitData 418813 where
  t0 := Elkies28.K28Q044.datum192.translatedRoot
  t1 := Elkies28.K28Q044.datum193.translatedRoot
  t2 := Elkies28.K28Q044.datum194.translatedRoot
  exponent := Elkies28.K28Q044.datum192.exponent
  root0 := Elkies28.K28Q044.datum192.root
  root1 := Elkies28.K28Q044.datum193.root
  root2 := Elkies28.K28Q044.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35209, by decide⟩ ⟨35210, by decide⟩ ⟨35211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139518) = [(35209, 2), (35210, 2), (35211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum192 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum193 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum194 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum192 (mem176 Elkies28.K28Q044.datum192 hm0) ⟨35209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum193 (mem176 Elkies28.K28Q044.datum193 hm1) ⟨35210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum194 (mem176 Elkies28.K28Q044.datum194 hm2) ⟨35211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139518

namespace Row139519
local instance : Fact (Nat.Prime 418861) := ⟨Elkies28.K28Q044.datum197.prime⟩
noncomputable def split : SplitData 418861 where
  t0 := Elkies28.K28Q044.datum197.translatedRoot
  t1 := Elkies28.K28Q044.datum198.translatedRoot
  t2 := Elkies28.K28Q044.datum199.translatedRoot
  exponent := Elkies28.K28Q044.datum197.exponent
  root0 := Elkies28.K28Q044.datum197.root
  root1 := Elkies28.K28Q044.datum198.root
  root2 := Elkies28.K28Q044.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35214, by decide⟩ ⟨35215, by decide⟩ ⟨35216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139519) = [(35214, 2), (35215, 2), (35216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum197 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum198 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum199 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum197 (mem176 Elkies28.K28Q044.datum197 hm0) ⟨35214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum198 (mem176 Elkies28.K28Q044.datum198 hm1) ⟨35215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum199 (mem176 Elkies28.K28Q044.datum199 hm2) ⟨35216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139519

namespace Row139520
local instance : Fact (Nat.Prime 418961) := ⟨Elkies28.K28Q044.datum207.prime⟩
noncomputable def split : SplitData 418961 where
  t0 := Elkies28.K28Q044.datum207.translatedRoot
  t1 := Elkies28.K28Q044.datum208.translatedRoot
  t2 := Elkies28.K28Q044.datum209.translatedRoot
  exponent := Elkies28.K28Q044.datum207.exponent
  root0 := Elkies28.K28Q044.datum207.root
  root1 := Elkies28.K28Q044.datum208.root
  root2 := Elkies28.K28Q044.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35224, by decide⟩ ⟨35225, by decide⟩ ⟨35226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139520) = [(35224, 2), (35225, 2), (35226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum207 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum208 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum209 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum207 (mem176 Elkies28.K28Q044.datum207 hm0) ⟨35224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum208 (mem176 Elkies28.K28Q044.datum208 hm1) ⟨35225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum209 (mem176 Elkies28.K28Q044.datum209 hm2) ⟨35226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139520

namespace Row139521
local instance : Fact (Nat.Prime 418993) := ⟨Elkies28.K28Q044.datum212.prime⟩
noncomputable def split : SplitData 418993 where
  t0 := Elkies28.K28Q044.datum212.translatedRoot
  t1 := Elkies28.K28Q044.datum213.translatedRoot
  t2 := Elkies28.K28Q044.datum214.translatedRoot
  exponent := Elkies28.K28Q044.datum212.exponent
  root0 := Elkies28.K28Q044.datum212.root
  root1 := Elkies28.K28Q044.datum213.root
  root2 := Elkies28.K28Q044.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35229, by decide⟩ ⟨35230, by decide⟩ ⟨35231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139521) = [(35229, 2), (35230, 2), (35231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum212 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum213 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum214 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum212 (mem176 Elkies28.K28Q044.datum212 hm0) ⟨35229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum213 (mem176 Elkies28.K28Q044.datum213 hm1) ⟨35230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum214 (mem176 Elkies28.K28Q044.datum214 hm2) ⟨35231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139521

namespace Row139522
local instance : Fact (Nat.Prime 419249) := ⟨Elkies28.K28Q044.datum226.prime⟩
noncomputable def split : SplitData 419249 where
  t0 := Elkies28.K28Q044.datum226.translatedRoot
  t1 := Elkies28.K28Q044.datum227.translatedRoot
  t2 := Elkies28.K28Q044.datum228.translatedRoot
  exponent := Elkies28.K28Q044.datum226.exponent
  root0 := Elkies28.K28Q044.datum226.root
  root1 := Elkies28.K28Q044.datum227.root
  root2 := Elkies28.K28Q044.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35243, by decide⟩ ⟨35244, by decide⟩ ⟨35245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139522) = [(35243, 2), (35244, 2), (35245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum226 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum227 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum228 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum226 (mem176 Elkies28.K28Q044.datum226 hm0) ⟨35243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum227 (mem176 Elkies28.K28Q044.datum227 hm1) ⟨35244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum228 (mem176 Elkies28.K28Q044.datum228 hm2) ⟨35245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139522

namespace Row139523
local instance : Fact (Nat.Prime 419303) := ⟨Elkies28.K28Q044.datum233.prime⟩
noncomputable def split : SplitData 419303 where
  t0 := Elkies28.K28Q044.datum233.translatedRoot
  t1 := Elkies28.K28Q044.datum234.translatedRoot
  t2 := Elkies28.K28Q044.datum235.translatedRoot
  exponent := Elkies28.K28Q044.datum233.exponent
  root0 := Elkies28.K28Q044.datum233.root
  root1 := Elkies28.K28Q044.datum234.root
  root2 := Elkies28.K28Q044.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35250, by decide⟩ ⟨35251, by decide⟩ ⟨35252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139523) = [(35250, 2), (35251, 2), (35252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum233 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum234 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum235 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum233 (mem176 Elkies28.K28Q044.datum233 hm0) ⟨35250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum234 (mem176 Elkies28.K28Q044.datum234 hm1) ⟨35251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum235 (mem176 Elkies28.K28Q044.datum235 hm2) ⟨35252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139523

namespace Row139524
local instance : Fact (Nat.Prime 419417) := ⟨Elkies28.K28Q044.datum239.prime⟩
noncomputable def split : SplitData 419417 where
  t0 := Elkies28.K28Q044.datum239.translatedRoot
  t1 := Elkies28.K28Q044.datum240.translatedRoot
  t2 := Elkies28.K28Q044.datum241.translatedRoot
  exponent := Elkies28.K28Q044.datum239.exponent
  root0 := Elkies28.K28Q044.datum239.root
  root1 := Elkies28.K28Q044.datum240.root
  root2 := Elkies28.K28Q044.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35256, by decide⟩ ⟨35257, by decide⟩ ⟨35258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139524) = [(35256, 2), (35257, 2), (35258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum239 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum240 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum241 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum239 (mem176 Elkies28.K28Q044.datum239 hm0) ⟨35256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum240 (mem176 Elkies28.K28Q044.datum240 hm1) ⟨35257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum241 (mem176 Elkies28.K28Q044.datum241 hm2) ⟨35258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139524

namespace Row139525
local instance : Fact (Nat.Prime 419429) := ⟨Elkies28.K28Q044.datum242.prime⟩
noncomputable def split : SplitData 419429 where
  t0 := Elkies28.K28Q044.datum242.translatedRoot
  t1 := Elkies28.K28Q044.datum243.translatedRoot
  t2 := Elkies28.K28Q044.datum244.translatedRoot
  exponent := Elkies28.K28Q044.datum242.exponent
  root0 := Elkies28.K28Q044.datum242.root
  root1 := Elkies28.K28Q044.datum243.root
  root2 := Elkies28.K28Q044.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35259, by decide⟩ ⟨35260, by decide⟩ ⟨35261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139525) = [(35259, 2), (35260, 2), (35261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum242 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum243 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum244 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum242 (mem176 Elkies28.K28Q044.datum242 hm0) ⟨35259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum243 (mem176 Elkies28.K28Q044.datum243 hm1) ⟨35260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum244 (mem176 Elkies28.K28Q044.datum244 hm2) ⟨35261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139525

namespace Row139526
local instance : Fact (Nat.Prime 419537) := ⟨Elkies28.K28Q044.datum251.prime⟩
noncomputable def split : SplitData 419537 where
  t0 := Elkies28.K28Q044.datum251.translatedRoot
  t1 := Elkies28.K28Q044.datum252.translatedRoot
  t2 := Elkies28.K28Q044.datum253.translatedRoot
  exponent := Elkies28.K28Q044.datum251.exponent
  root0 := Elkies28.K28Q044.datum251.root
  root1 := Elkies28.K28Q044.datum252.root
  root2 := Elkies28.K28Q044.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35268, by decide⟩ ⟨35269, by decide⟩ ⟨35270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139526) = [(35268, 2), (35269, 2), (35270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum251 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum252 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum253 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum251 (mem176 Elkies28.K28Q044.datum251 hm0) ⟨35268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum252 (mem176 Elkies28.K28Q044.datum252 hm1) ⟨35269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum253 (mem176 Elkies28.K28Q044.datum253 hm2) ⟨35270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139526

namespace Row139527
local instance : Fact (Nat.Prime 419603) := ⟨Elkies28.K28Q044.datum259.prime⟩
noncomputable def split : SplitData 419603 where
  t0 := Elkies28.K28Q044.datum259.translatedRoot
  t1 := Elkies28.K28Q044.datum260.translatedRoot
  t2 := Elkies28.K28Q044.datum261.translatedRoot
  exponent := Elkies28.K28Q044.datum259.exponent
  root0 := Elkies28.K28Q044.datum259.root
  root1 := Elkies28.K28Q044.datum260.root
  root2 := Elkies28.K28Q044.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35276, by decide⟩ ⟨35277, by decide⟩ ⟨35278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139527) = [(35276, 2), (35277, 2), (35278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum259 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum260 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum261 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum259 (mem176 Elkies28.K28Q044.datum259 hm0) ⟨35276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum260 (mem176 Elkies28.K28Q044.datum260 hm1) ⟨35277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum261 (mem176 Elkies28.K28Q044.datum261 hm2) ⟨35278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139527

namespace Row139528
local instance : Fact (Nat.Prime 419651) := ⟨Elkies28.K28Q044.datum264.prime⟩
noncomputable def split : SplitData 419651 where
  t0 := Elkies28.K28Q044.datum264.translatedRoot
  t1 := Elkies28.K28Q044.datum265.translatedRoot
  t2 := Elkies28.K28Q044.datum266.translatedRoot
  exponent := Elkies28.K28Q044.datum264.exponent
  root0 := Elkies28.K28Q044.datum264.root
  root1 := Elkies28.K28Q044.datum265.root
  root2 := Elkies28.K28Q044.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35281, by decide⟩ ⟨35282, by decide⟩ ⟨35283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139528) = [(35281, 2), (35282, 2), (35283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum264 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum265 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum266 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum264 (mem176 Elkies28.K28Q044.datum264 hm0) ⟨35281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum265 (mem176 Elkies28.K28Q044.datum265 hm1) ⟨35282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum266 (mem176 Elkies28.K28Q044.datum266 hm2) ⟨35283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139528

namespace Row139529
local instance : Fact (Nat.Prime 420269) := ⟨Elkies28.K28Q044.datum291.prime⟩
noncomputable def split : SplitData 420269 where
  t0 := Elkies28.K28Q044.datum291.translatedRoot
  t1 := Elkies28.K28Q044.datum292.translatedRoot
  t2 := Elkies28.K28Q044.datum293.translatedRoot
  exponent := Elkies28.K28Q044.datum291.exponent
  root0 := Elkies28.K28Q044.datum291.root
  root1 := Elkies28.K28Q044.datum292.root
  root2 := Elkies28.K28Q044.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35308, by decide⟩ ⟨35309, by decide⟩ ⟨35310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139529) = [(35308, 2), (35309, 2), (35310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum291 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum292 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum293 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum291 (mem176 Elkies28.K28Q044.datum291 hm0) ⟨35308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum292 (mem176 Elkies28.K28Q044.datum292 hm1) ⟨35309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum293 (mem176 Elkies28.K28Q044.datum293 hm2) ⟨35310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139529

namespace Row139530
local instance : Fact (Nat.Prime 420313) := ⟨Elkies28.K28Q044.datum297.prime⟩
noncomputable def split : SplitData 420313 where
  t0 := Elkies28.K28Q044.datum297.translatedRoot
  t1 := Elkies28.K28Q044.datum298.translatedRoot
  t2 := Elkies28.K28Q044.datum299.translatedRoot
  exponent := Elkies28.K28Q044.datum297.exponent
  root0 := Elkies28.K28Q044.datum297.root
  root1 := Elkies28.K28Q044.datum298.root
  root2 := Elkies28.K28Q044.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35314, by decide⟩ ⟨35315, by decide⟩ ⟨35316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139530) = [(35314, 2), (35315, 2), (35316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum297 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum298 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum299 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum297 (mem176 Elkies28.K28Q044.datum297 hm0) ⟨35314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum298 (mem176 Elkies28.K28Q044.datum298 hm1) ⟨35315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum299 (mem176 Elkies28.K28Q044.datum299 hm2) ⟨35316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139530

namespace Row139531
local instance : Fact (Nat.Prime 420331) := ⟨Elkies28.K28Q044.datum301.prime⟩
noncomputable def split : SplitData 420331 where
  t0 := Elkies28.K28Q044.datum301.translatedRoot
  t1 := Elkies28.K28Q044.datum302.translatedRoot
  t2 := Elkies28.K28Q044.datum303.translatedRoot
  exponent := Elkies28.K28Q044.datum301.exponent
  root0 := Elkies28.K28Q044.datum301.root
  root1 := Elkies28.K28Q044.datum302.root
  root2 := Elkies28.K28Q044.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35318, by decide⟩ ⟨35319, by decide⟩ ⟨35320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139531) = [(35318, 2), (35319, 2), (35320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum301 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum302 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum303 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum301 (mem176 Elkies28.K28Q044.datum301 hm0) ⟨35318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum302 (mem176 Elkies28.K28Q044.datum302 hm1) ⟨35319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum303 (mem176 Elkies28.K28Q044.datum303 hm2) ⟨35320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139531

namespace Row139532
local instance : Fact (Nat.Prime 420349) := ⟨Elkies28.K28Q044.datum304.prime⟩
noncomputable def split : SplitData 420349 where
  t0 := Elkies28.K28Q044.datum304.translatedRoot
  t1 := Elkies28.K28Q044.datum305.translatedRoot
  t2 := Elkies28.K28Q044.datum306.translatedRoot
  exponent := Elkies28.K28Q044.datum304.exponent
  root0 := Elkies28.K28Q044.datum304.root
  root1 := Elkies28.K28Q044.datum305.root
  root2 := Elkies28.K28Q044.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35321, by decide⟩ ⟨35322, by decide⟩ ⟨35323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139532) = [(35321, 2), (35322, 2), (35323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum304 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum305 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum306 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum304 (mem176 Elkies28.K28Q044.datum304 hm0) ⟨35321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum305 (mem176 Elkies28.K28Q044.datum305 hm1) ⟨35322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum306 (mem176 Elkies28.K28Q044.datum306 hm2) ⟨35323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139532

namespace Row139533
local instance : Fact (Nat.Prime 420467) := ⟨Elkies28.K28Q044.datum310.prime⟩
noncomputable def split : SplitData 420467 where
  t0 := Elkies28.K28Q044.datum310.translatedRoot
  t1 := Elkies28.K28Q044.datum311.translatedRoot
  t2 := Elkies28.K28Q044.datum312.translatedRoot
  exponent := Elkies28.K28Q044.datum310.exponent
  root0 := Elkies28.K28Q044.datum310.root
  root1 := Elkies28.K28Q044.datum311.root
  root2 := Elkies28.K28Q044.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35327, by decide⟩ ⟨35328, by decide⟩ ⟨35329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139533) = [(35327, 2), (35328, 2), (35329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum310 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum311 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum312 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum310 (mem176 Elkies28.K28Q044.datum310 hm0) ⟨35327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum311 (mem176 Elkies28.K28Q044.datum311 hm1) ⟨35328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum312 (mem176 Elkies28.K28Q044.datum312 hm2) ⟨35329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139533

namespace Row139534
local instance : Fact (Nat.Prime 420479) := ⟨Elkies28.K28Q044.datum313.prime⟩
noncomputable def split : SplitData 420479 where
  t0 := Elkies28.K28Q044.datum313.translatedRoot
  t1 := Elkies28.K28Q044.datum314.translatedRoot
  t2 := Elkies28.K28Q044.datum315.translatedRoot
  exponent := Elkies28.K28Q044.datum313.exponent
  root0 := Elkies28.K28Q044.datum313.root
  root1 := Elkies28.K28Q044.datum314.root
  root2 := Elkies28.K28Q044.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35330, by decide⟩ ⟨35331, by decide⟩ ⟨35332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139534) = [(35330, 2), (35331, 2), (35332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum313 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum314 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum315 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum313 (mem176 Elkies28.K28Q044.datum313 hm0) ⟨35330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum314 (mem176 Elkies28.K28Q044.datum314 hm1) ⟨35331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum315 (mem176 Elkies28.K28Q044.datum315 hm2) ⟨35332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139534

namespace Row139535
local instance : Fact (Nat.Prime 420503) := ⟨Elkies28.K28Q044.datum317.prime⟩
noncomputable def split : SplitData 420503 where
  t0 := Elkies28.K28Q044.datum317.translatedRoot
  t1 := Elkies28.K28Q044.datum318.translatedRoot
  t2 := Elkies28.K28Q044.datum319.translatedRoot
  exponent := Elkies28.K28Q044.datum317.exponent
  root0 := Elkies28.K28Q044.datum317.root
  root1 := Elkies28.K28Q044.datum318.root
  root2 := Elkies28.K28Q044.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35334, by decide⟩ ⟨35335, by decide⟩ ⟨35336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139535) = [(35334, 2), (35335, 2), (35336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum317 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum318 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum319 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum317 (mem176 Elkies28.K28Q044.datum317 hm0) ⟨35334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum318 (mem176 Elkies28.K28Q044.datum318 hm1) ⟨35335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum319 (mem176 Elkies28.K28Q044.datum319 hm2) ⟨35336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139535

namespace Row139536
local instance : Fact (Nat.Prime 420569) := ⟨Elkies28.K28Q044.datum321.prime⟩
noncomputable def split : SplitData 420569 where
  t0 := Elkies28.K28Q044.datum321.translatedRoot
  t1 := Elkies28.K28Q044.datum322.translatedRoot
  t2 := Elkies28.K28Q044.datum323.translatedRoot
  exponent := Elkies28.K28Q044.datum321.exponent
  root0 := Elkies28.K28Q044.datum321.root
  root1 := Elkies28.K28Q044.datum322.root
  root2 := Elkies28.K28Q044.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35338, by decide⟩ ⟨35339, by decide⟩ ⟨35340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139536) = [(35338, 2), (35339, 2), (35340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum321 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum322 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum323 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum321 (mem176 Elkies28.K28Q044.datum321 hm0) ⟨35338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum322 (mem176 Elkies28.K28Q044.datum322 hm1) ⟨35339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum323 (mem176 Elkies28.K28Q044.datum323 hm2) ⟨35340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139536

namespace Row139537
local instance : Fact (Nat.Prime 420613) := ⟨Elkies28.K28Q044.datum326.prime⟩
noncomputable def split : SplitData 420613 where
  t0 := Elkies28.K28Q044.datum326.translatedRoot
  t1 := Elkies28.K28Q044.datum327.translatedRoot
  t2 := Elkies28.K28Q044.datum328.translatedRoot
  exponent := Elkies28.K28Q044.datum326.exponent
  root0 := Elkies28.K28Q044.datum326.root
  root1 := Elkies28.K28Q044.datum327.root
  root2 := Elkies28.K28Q044.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35343, by decide⟩ ⟨35344, by decide⟩ ⟨35345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139537) = [(35343, 2), (35344, 2), (35345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum326 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum327 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum328 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum326 (mem176 Elkies28.K28Q044.datum326 hm0) ⟨35343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum327 (mem176 Elkies28.K28Q044.datum327 hm1) ⟨35344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum328 (mem176 Elkies28.K28Q044.datum328 hm2) ⟨35345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139537

namespace Row139538
local instance : Fact (Nat.Prime 420677) := ⟨Elkies28.K28Q044.datum330.prime⟩
noncomputable def split : SplitData 420677 where
  t0 := Elkies28.K28Q044.datum330.translatedRoot
  t1 := Elkies28.K28Q044.datum331.translatedRoot
  t2 := Elkies28.K28Q044.datum332.translatedRoot
  exponent := Elkies28.K28Q044.datum330.exponent
  root0 := Elkies28.K28Q044.datum330.root
  root1 := Elkies28.K28Q044.datum331.root
  root2 := Elkies28.K28Q044.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35347, by decide⟩ ⟨35348, by decide⟩ ⟨35349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139538) = [(35347, 2), (35348, 2), (35349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum330 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum331 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum332 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum330 (mem176 Elkies28.K28Q044.datum330 hm0) ⟨35347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum331 (mem176 Elkies28.K28Q044.datum331 hm1) ⟨35348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum332 (mem176 Elkies28.K28Q044.datum332 hm2) ⟨35349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139538

namespace Row139539
local instance : Fact (Nat.Prime 420779) := ⟨Elkies28.K28Q044.datum336.prime⟩
noncomputable def split : SplitData 420779 where
  t0 := Elkies28.K28Q044.datum336.translatedRoot
  t1 := Elkies28.K28Q044.datum337.translatedRoot
  t2 := Elkies28.K28Q044.datum338.translatedRoot
  exponent := Elkies28.K28Q044.datum336.exponent
  root0 := Elkies28.K28Q044.datum336.root
  root1 := Elkies28.K28Q044.datum337.root
  root2 := Elkies28.K28Q044.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35353, by decide⟩ ⟨35354, by decide⟩ ⟨35355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139539) = [(35353, 2), (35354, 2), (35355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum336 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum337 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum338 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum336 (mem176 Elkies28.K28Q044.datum336 hm0) ⟨35353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum337 (mem176 Elkies28.K28Q044.datum337 hm1) ⟨35354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum338 (mem176 Elkies28.K28Q044.datum338 hm2) ⟨35355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139539

namespace Row139540
local instance : Fact (Nat.Prime 420967) := ⟨Elkies28.K28Q044.datum344.prime⟩
noncomputable def split : SplitData 420967 where
  t0 := Elkies28.K28Q044.datum344.translatedRoot
  t1 := Elkies28.K28Q044.datum345.translatedRoot
  t2 := Elkies28.K28Q044.datum346.translatedRoot
  exponent := Elkies28.K28Q044.datum344.exponent
  root0 := Elkies28.K28Q044.datum344.root
  root1 := Elkies28.K28Q044.datum345.root
  root2 := Elkies28.K28Q044.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35361, by decide⟩ ⟨35362, by decide⟩ ⟨35363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139540) = [(35361, 2), (35362, 2), (35363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum344 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum345 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum346 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum344 (mem176 Elkies28.K28Q044.datum344 hm0) ⟨35361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum345 (mem176 Elkies28.K28Q044.datum345 hm1) ⟨35362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum346 (mem176 Elkies28.K28Q044.datum346 hm2) ⟨35363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139540

namespace Row139541
local instance : Fact (Nat.Prime 420977) := ⟨Elkies28.K28Q044.datum347.prime⟩
noncomputable def split : SplitData 420977 where
  t0 := Elkies28.K28Q044.datum347.translatedRoot
  t1 := Elkies28.K28Q044.datum348.translatedRoot
  t2 := Elkies28.K28Q044.datum349.translatedRoot
  exponent := Elkies28.K28Q044.datum347.exponent
  root0 := Elkies28.K28Q044.datum347.root
  root1 := Elkies28.K28Q044.datum348.root
  root2 := Elkies28.K28Q044.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35364, by decide⟩ ⟨35365, by decide⟩ ⟨35366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139541) = [(35364, 2), (35365, 2), (35366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum347 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum348 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum349 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum347 (mem176 Elkies28.K28Q044.datum347 hm0) ⟨35364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum348 (mem176 Elkies28.K28Q044.datum348 hm1) ⟨35365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum349 (mem176 Elkies28.K28Q044.datum349 hm2) ⟨35366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139541

namespace Row139542
local instance : Fact (Nat.Prime 420997) := ⟨Elkies28.K28Q044.datum350.prime⟩
noncomputable def split : SplitData 420997 where
  t0 := Elkies28.K28Q044.datum350.translatedRoot
  t1 := Elkies28.K28Q044.datum351.translatedRoot
  t2 := Elkies28.K28Q044.datum352.translatedRoot
  exponent := Elkies28.K28Q044.datum350.exponent
  root0 := Elkies28.K28Q044.datum350.root
  root1 := Elkies28.K28Q044.datum351.root
  root2 := Elkies28.K28Q044.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35367, by decide⟩ ⟨35368, by decide⟩ ⟨35369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139542) = [(35367, 2), (35368, 2), (35369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum350 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum351 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum352 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum350 (mem176 Elkies28.K28Q044.datum350 hm0) ⟨35367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum351 (mem176 Elkies28.K28Q044.datum351 hm1) ⟨35368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum352 (mem176 Elkies28.K28Q044.datum352 hm2) ⟨35369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139542

namespace Row139543
local instance : Fact (Nat.Prime 421049) := ⟨Elkies28.K28Q044.datum356.prime⟩
noncomputable def split : SplitData 421049 where
  t0 := Elkies28.K28Q044.datum356.translatedRoot
  t1 := Elkies28.K28Q044.datum357.translatedRoot
  t2 := Elkies28.K28Q044.datum358.translatedRoot
  exponent := Elkies28.K28Q044.datum356.exponent
  root0 := Elkies28.K28Q044.datum356.root
  root1 := Elkies28.K28Q044.datum357.root
  root2 := Elkies28.K28Q044.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35373, by decide⟩ ⟨35374, by decide⟩ ⟨35375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139543) = [(35373, 2), (35374, 2), (35375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum356 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum357 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum358 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum356 (mem176 Elkies28.K28Q044.datum356 hm0) ⟨35373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum357 (mem176 Elkies28.K28Q044.datum357 hm1) ⟨35374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum358 (mem176 Elkies28.K28Q044.datum358 hm2) ⟨35375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139543

namespace Row139544
local instance : Fact (Nat.Prime 421081) := ⟨Elkies28.K28Q044.datum359.prime⟩
noncomputable def split : SplitData 421081 where
  t0 := Elkies28.K28Q044.datum359.translatedRoot
  t1 := Elkies28.K28Q044.datum360.translatedRoot
  t2 := Elkies28.K28Q044.datum361.translatedRoot
  exponent := Elkies28.K28Q044.datum359.exponent
  root0 := Elkies28.K28Q044.datum359.root
  root1 := Elkies28.K28Q044.datum360.root
  root2 := Elkies28.K28Q044.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35376, by decide⟩ ⟨35377, by decide⟩ ⟨35378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139544) = [(35376, 2), (35377, 2), (35378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum359 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum360 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum361 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum359 (mem176 Elkies28.K28Q044.datum359 hm0) ⟨35376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum360 (mem176 Elkies28.K28Q044.datum360 hm1) ⟨35377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum361 (mem176 Elkies28.K28Q044.datum361 hm2) ⟨35378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139544

namespace Row139545
local instance : Fact (Nat.Prime 421121) := ⟨Elkies28.K28Q044.datum363.prime⟩
noncomputable def split : SplitData 421121 where
  t0 := Elkies28.K28Q044.datum363.translatedRoot
  t1 := Elkies28.K28Q044.datum364.translatedRoot
  t2 := Elkies28.K28Q044.datum365.translatedRoot
  exponent := Elkies28.K28Q044.datum363.exponent
  root0 := Elkies28.K28Q044.datum363.root
  root1 := Elkies28.K28Q044.datum364.root
  root2 := Elkies28.K28Q044.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35380, by decide⟩ ⟨35381, by decide⟩ ⟨35382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139545) = [(35380, 2), (35381, 2), (35382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum363 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum364 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum365 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum363 (mem176 Elkies28.K28Q044.datum363 hm0) ⟨35380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum364 (mem176 Elkies28.K28Q044.datum364 hm1) ⟨35381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum365 (mem176 Elkies28.K28Q044.datum365 hm2) ⟨35382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139545

namespace Row139546
local instance : Fact (Nat.Prime 421123) := ⟨Elkies28.K28Q044.datum366.prime⟩
noncomputable def split : SplitData 421123 where
  t0 := Elkies28.K28Q044.datum366.translatedRoot
  t1 := Elkies28.K28Q044.datum367.translatedRoot
  t2 := Elkies28.K28Q044.datum368.translatedRoot
  exponent := Elkies28.K28Q044.datum366.exponent
  root0 := Elkies28.K28Q044.datum366.root
  root1 := Elkies28.K28Q044.datum367.root
  root2 := Elkies28.K28Q044.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35383, by decide⟩ ⟨35384, by decide⟩ ⟨35385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139546) = [(35383, 2), (35384, 2), (35385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum366 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum367 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum368 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum366 (mem176 Elkies28.K28Q044.datum366 hm0) ⟨35383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum367 (mem176 Elkies28.K28Q044.datum367 hm1) ⟨35384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum368 (mem176 Elkies28.K28Q044.datum368 hm2) ⟨35385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139546

namespace Row139547
local instance : Fact (Nat.Prime 421163) := ⟨Elkies28.K28Q044.datum371.prime⟩
noncomputable def split : SplitData 421163 where
  t0 := Elkies28.K28Q044.datum371.translatedRoot
  t1 := Elkies28.K28Q044.datum372.translatedRoot
  t2 := Elkies28.K28Q044.datum373.translatedRoot
  exponent := Elkies28.K28Q044.datum371.exponent
  root0 := Elkies28.K28Q044.datum371.root
  root1 := Elkies28.K28Q044.datum372.root
  root2 := Elkies28.K28Q044.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35388, by decide⟩ ⟨35389, by decide⟩ ⟨35390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139547) = [(35388, 2), (35389, 2), (35390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum371 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum372 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum373 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum371 (mem176 Elkies28.K28Q044.datum371 hm0) ⟨35388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum372 (mem176 Elkies28.K28Q044.datum372 hm1) ⟨35389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum373 (mem176 Elkies28.K28Q044.datum373 hm2) ⟨35390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139547

def part000 : List (Fin 149155) := [rowFin 139448, rowFin 139449, rowFin 139450, rowFin 139451, rowFin 139452, rowFin 139453, rowFin 139454, rowFin 139455, rowFin 139456, rowFin 139457]

def part001 : List (Fin 149155) := [rowFin 139458, rowFin 139459, rowFin 139460, rowFin 139461, rowFin 139462, rowFin 139463, rowFin 139464, rowFin 139465, rowFin 139466, rowFin 139467]

def part002 : List (Fin 149155) := [rowFin 139468, rowFin 139469, rowFin 139470, rowFin 139471, rowFin 139472, rowFin 139473, rowFin 139474, rowFin 139475, rowFin 139476, rowFin 139477]

def part003 : List (Fin 149155) := [rowFin 139478, rowFin 139479, rowFin 139480, rowFin 139481, rowFin 139482, rowFin 139483, rowFin 139484, rowFin 139485, rowFin 139486, rowFin 139487]

def part004 : List (Fin 149155) := [rowFin 139488, rowFin 139489, rowFin 139490, rowFin 139491, rowFin 139492, rowFin 139493, rowFin 139494, rowFin 139495, rowFin 139496, rowFin 139497]

def part005 : List (Fin 149155) := [rowFin 139498, rowFin 139499, rowFin 139500, rowFin 139501, rowFin 139502, rowFin 139503, rowFin 139504, rowFin 139505, rowFin 139506, rowFin 139507]

def part006 : List (Fin 149155) := [rowFin 139508, rowFin 139509, rowFin 139510, rowFin 139511, rowFin 139512, rowFin 139513, rowFin 139514, rowFin 139515, rowFin 139516, rowFin 139517]

def part007 : List (Fin 149155) := [rowFin 139518, rowFin 139519, rowFin 139520, rowFin 139521, rowFin 139522, rowFin 139523, rowFin 139524, rowFin 139525, rowFin 139526, rowFin 139527]

def part008 : List (Fin 149155) := [rowFin 139528, rowFin 139529, rowFin 139530, rowFin 139531, rowFin 139532, rowFin 139533, rowFin 139534, rowFin 139535, rowFin 139536, rowFin 139537]

def part009 : List (Fin 149155) := [rowFin 139538, rowFin 139539, rowFin 139540, rowFin 139541, rowFin 139542, rowFin 139543, rowFin 139544, rowFin 139545, rowFin 139546, rowFin 139547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139448.done (And.intro Row139449.done (And.intro Row139450.done (And.intro Row139451.done (And.intro Row139452.done (And.intro Row139453.done (And.intro Row139454.done (And.intro Row139455.done (And.intro Row139456.done (Row139457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139458.done (And.intro Row139459.done (And.intro Row139460.done (And.intro Row139461.done (And.intro Row139462.done (And.intro Row139463.done (And.intro Row139464.done (And.intro Row139465.done (And.intro Row139466.done (Row139467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139468.done (And.intro Row139469.done (And.intro Row139470.done (And.intro Row139471.done (And.intro Row139472.done (And.intro Row139473.done (And.intro Row139474.done (And.intro Row139475.done (And.intro Row139476.done (Row139477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139478.done (And.intro Row139479.done (And.intro Row139480.done (And.intro Row139481.done (And.intro Row139482.done (And.intro Row139483.done (And.intro Row139484.done (And.intro Row139485.done (And.intro Row139486.done (Row139487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139488.done (And.intro Row139489.done (And.intro Row139490.done (And.intro Row139491.done (And.intro Row139492.done (And.intro Row139493.done (And.intro Row139494.done (And.intro Row139495.done (And.intro Row139496.done (Row139497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139498.done (And.intro Row139499.done (And.intro Row139500.done (And.intro Row139501.done (And.intro Row139502.done (And.intro Row139503.done (And.intro Row139504.done (And.intro Row139505.done (And.intro Row139506.done (Row139507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139508.done (And.intro Row139509.done (And.intro Row139510.done (And.intro Row139511.done (And.intro Row139512.done (And.intro Row139513.done (And.intro Row139514.done (And.intro Row139515.done (And.intro Row139516.done (Row139517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139518.done (And.intro Row139519.done (And.intro Row139520.done (And.intro Row139521.done (And.intro Row139522.done (And.intro Row139523.done (And.intro Row139524.done (And.intro Row139525.done (And.intro Row139526.done (Row139527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139528.done (And.intro Row139529.done (And.intro Row139530.done (And.intro Row139531.done (And.intro Row139532.done (And.intro Row139533.done (And.intro Row139534.done (And.intro Row139535.done (And.intro Row139536.done (Row139537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139538.done (And.intro Row139539.done (And.intro Row139540.done (And.intro Row139541.done (And.intro Row139542.done (And.intro Row139543.done (And.intro Row139544.done (And.intro Row139545.done (And.intro Row139546.done (Row139547.done)))))))))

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
end Elkies28.ScalarShards.G059
