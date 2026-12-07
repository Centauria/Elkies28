import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R024

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G008
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem024 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C024.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

namespace Row134445
local instance : Fact (Nat.Prime 48281) := ⟨Elkies28.K28R024.datum072.prime⟩
noncomputable def split : SplitData 48281 where
  t0 := Elkies28.K28R024.datum072.translatedRoot
  t1 := Elkies28.K28R024.datum073.translatedRoot
  t2 := Elkies28.K28R024.datum074.translatedRoot
  exponent := Elkies28.K28R024.datum072.exponent
  root0 := Elkies28.K28R024.datum072.root
  root1 := Elkies28.K28R024.datum073.root
  root2 := Elkies28.K28R024.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4887, by decide⟩ ⟨4888, by decide⟩ ⟨4889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134445) = [(4887, 2), (4888, 2), (4889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum072 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum073 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum074 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum072 (mem024 Elkies28.K28R024.datum072 hm0) ⟨4887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum073 (mem024 Elkies28.K28R024.datum073 hm1) ⟨4888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum074 (mem024 Elkies28.K28R024.datum074 hm2) ⟨4889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134445

namespace Row134446
local instance : Fact (Nat.Prime 48371) := ⟨Elkies28.K28R024.datum076.prime⟩
noncomputable def split : SplitData 48371 where
  t0 := Elkies28.K28R024.datum076.translatedRoot
  t1 := Elkies28.K28R024.datum077.translatedRoot
  t2 := Elkies28.K28R024.datum078.translatedRoot
  exponent := Elkies28.K28R024.datum076.exponent
  root0 := Elkies28.K28R024.datum076.root
  root1 := Elkies28.K28R024.datum077.root
  root2 := Elkies28.K28R024.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨4891, by decide⟩ ⟨4892, by decide⟩ ⟨4893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134446) = [(4891, 2), (4892, 2), (4893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum076 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum077 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum078 ∈ Elkies28.K28C024.rawData := by simp [Elkies28.K28C024.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R024.datum076 (mem024 Elkies28.K28R024.datum076 hm0) ⟨4891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum077 (mem024 Elkies28.K28R024.datum077 hm1) ⟨4892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R024.datum078 (mem024 Elkies28.K28R024.datum078 hm2) ⟨4893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134446

def part000 : List (Fin 149155) := [rowFin 134445, rowFin 134446]

def indices : List (Fin 149155) := part000 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134445.done (Row134446.done)

theorem proofs : indices.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofs000, (by simp)⟩

theorem done {i : Fin 149155} (hi : i ∈ indices) :
    ordinaryPi (FullData.A.row i) = 0 :=
  (List.forall_iff_forall_mem.mp proofs) i hi


end
end Elkies28.ScalarShards.G008
