import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z030
import roots.K28Z031

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G132
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem391 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C391.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem392 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C392.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

private lemma mem393 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C393.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem394 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C394.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem395 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C395.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N049.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row146748
local instance : Fact (Nat.Prime 998759) := ⟨Elkies28.K28Z030.datum972.prime⟩
noncomputable def split : SplitData 998759 where
  t0 := Elkies28.K28Z030.datum972.translatedRoot
  t1 := Elkies28.K28Z030.datum973.translatedRoot
  t2 := Elkies28.K28Z030.datum974.translatedRoot
  exponent := Elkies28.K28Z030.datum972.exponent
  root0 := Elkies28.K28Z030.datum972.root
  root1 := Elkies28.K28Z030.datum973.root
  root2 := Elkies28.K28Z030.datum974.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78389, by decide⟩ ⟨78390, by decide⟩ ⟨78391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146748) = [(78389, 2), (78390, 2), (78391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum972 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum973 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum974 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum972 (mem391 Elkies28.K28Z030.datum972 hm0) ⟨78389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum973 (mem391 Elkies28.K28Z030.datum973 hm1) ⟨78390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum974 (mem391 Elkies28.K28Z030.datum974 hm2) ⟨78391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146748

namespace Row146749
local instance : Fact (Nat.Prime 998779) := ⟨Elkies28.K28Z030.datum975.prime⟩
noncomputable def split : SplitData 998779 where
  t0 := Elkies28.K28Z030.datum975.translatedRoot
  t1 := Elkies28.K28Z030.datum976.translatedRoot
  t2 := Elkies28.K28Z030.datum977.translatedRoot
  exponent := Elkies28.K28Z030.datum975.exponent
  root0 := Elkies28.K28Z030.datum975.root
  root1 := Elkies28.K28Z030.datum976.root
  root2 := Elkies28.K28Z030.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78392, by decide⟩ ⟨78393, by decide⟩ ⟨78394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146749) = [(78392, 2), (78393, 2), (78394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum975 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum976 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum977 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum975 (mem391 Elkies28.K28Z030.datum975 hm0) ⟨78392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum976 (mem391 Elkies28.K28Z030.datum976 hm1) ⟨78393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum977 (mem391 Elkies28.K28Z030.datum977 hm2) ⟨78394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146749

namespace Row146750
local instance : Fact (Nat.Prime 998813) := ⟨Elkies28.K28Z030.datum978.prime⟩
noncomputable def split : SplitData 998813 where
  t0 := Elkies28.K28Z030.datum978.translatedRoot
  t1 := Elkies28.K28Z030.datum979.translatedRoot
  t2 := Elkies28.K28Z030.datum980.translatedRoot
  exponent := Elkies28.K28Z030.datum978.exponent
  root0 := Elkies28.K28Z030.datum978.root
  root1 := Elkies28.K28Z030.datum979.root
  root2 := Elkies28.K28Z030.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78395, by decide⟩ ⟨78396, by decide⟩ ⟨78397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146750) = [(78395, 2), (78396, 2), (78397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum978 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum979 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum980 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum978 (mem391 Elkies28.K28Z030.datum978 hm0) ⟨78395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum979 (mem391 Elkies28.K28Z030.datum979 hm1) ⟨78396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum980 (mem391 Elkies28.K28Z030.datum980 hm2) ⟨78397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146750

namespace Row146751
local instance : Fact (Nat.Prime 998839) := ⟨Elkies28.K28Z030.datum981.prime⟩
noncomputable def split : SplitData 998839 where
  t0 := Elkies28.K28Z030.datum981.translatedRoot
  t1 := Elkies28.K28Z030.datum982.translatedRoot
  t2 := Elkies28.K28Z030.datum983.translatedRoot
  exponent := Elkies28.K28Z030.datum981.exponent
  root0 := Elkies28.K28Z030.datum981.root
  root1 := Elkies28.K28Z030.datum982.root
  root2 := Elkies28.K28Z030.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78398, by decide⟩ ⟨78399, by decide⟩ ⟨78400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146751) = [(78398, 2), (78399, 2), (78400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum981 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum982 ∈ Elkies28.K28C391.rawData := by simp [Elkies28.K28C391.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum983 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum981 (mem391 Elkies28.K28Z030.datum981 hm0) ⟨78398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum982 (mem391 Elkies28.K28Z030.datum982 hm1) ⟨78399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum983 (mem392 Elkies28.K28Z030.datum983 hm2) ⟨78400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146751

namespace Row146752
local instance : Fact (Nat.Prime 998843) := ⟨Elkies28.K28Z030.datum984.prime⟩
noncomputable def split : SplitData 998843 where
  t0 := Elkies28.K28Z030.datum984.translatedRoot
  t1 := Elkies28.K28Z030.datum985.translatedRoot
  t2 := Elkies28.K28Z030.datum986.translatedRoot
  exponent := Elkies28.K28Z030.datum984.exponent
  root0 := Elkies28.K28Z030.datum984.root
  root1 := Elkies28.K28Z030.datum985.root
  root2 := Elkies28.K28Z030.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78401, by decide⟩ ⟨78402, by decide⟩ ⟨78403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146752) = [(78401, 2), (78402, 2), (78403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum984 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum985 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum986 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum984 (mem392 Elkies28.K28Z030.datum984 hm0) ⟨78401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum985 (mem392 Elkies28.K28Z030.datum985 hm1) ⟨78402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum986 (mem392 Elkies28.K28Z030.datum986 hm2) ⟨78403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146752

namespace Row146753
local instance : Fact (Nat.Prime 998917) := ⟨Elkies28.K28Z030.datum988.prime⟩
noncomputable def split : SplitData 998917 where
  t0 := Elkies28.K28Z030.datum988.translatedRoot
  t1 := Elkies28.K28Z030.datum989.translatedRoot
  t2 := Elkies28.K28Z030.datum990.translatedRoot
  exponent := Elkies28.K28Z030.datum988.exponent
  root0 := Elkies28.K28Z030.datum988.root
  root1 := Elkies28.K28Z030.datum989.root
  root2 := Elkies28.K28Z030.datum990.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78405, by decide⟩ ⟨78406, by decide⟩ ⟨78407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146753) = [(78405, 2), (78406, 2), (78407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum988 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum989 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum990 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum988 (mem392 Elkies28.K28Z030.datum988 hm0) ⟨78405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum989 (mem392 Elkies28.K28Z030.datum989 hm1) ⟨78406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum990 (mem392 Elkies28.K28Z030.datum990 hm2) ⟨78407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146753

namespace Row146754
local instance : Fact (Nat.Prime 998957) := ⟨Elkies28.K28Z030.datum995.prime⟩
noncomputable def split : SplitData 998957 where
  t0 := Elkies28.K28Z030.datum995.translatedRoot
  t1 := Elkies28.K28Z030.datum996.translatedRoot
  t2 := Elkies28.K28Z030.datum997.translatedRoot
  exponent := Elkies28.K28Z030.datum995.exponent
  root0 := Elkies28.K28Z030.datum995.root
  root1 := Elkies28.K28Z030.datum996.root
  root2 := Elkies28.K28Z030.datum997.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78412, by decide⟩ ⟨78413, by decide⟩ ⟨78414, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146754) = [(78412, 2), (78413, 2), (78414, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum995 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum996 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum997 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum995 (mem392 Elkies28.K28Z030.datum995 hm0) ⟨78412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum996 (mem392 Elkies28.K28Z030.datum996 hm1) ⟨78413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum997 (mem392 Elkies28.K28Z030.datum997 hm2) ⟨78414, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146754

namespace Row146755
local instance : Fact (Nat.Prime 999007) := ⟨Elkies28.K28Z031.datum000.prime⟩
noncomputable def split : SplitData 999007 where
  t0 := Elkies28.K28Z031.datum000.translatedRoot
  t1 := Elkies28.K28Z031.datum001.translatedRoot
  t2 := Elkies28.K28Z031.datum002.translatedRoot
  exponent := Elkies28.K28Z031.datum000.exponent
  root0 := Elkies28.K28Z031.datum000.root
  root1 := Elkies28.K28Z031.datum001.root
  root2 := Elkies28.K28Z031.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78417, by decide⟩ ⟨78418, by decide⟩ ⟨78419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146755) = [(78417, 2), (78418, 2), (78419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum000 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum001 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum002 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum000 (mem392 Elkies28.K28Z031.datum000 hm0) ⟨78417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum001 (mem392 Elkies28.K28Z031.datum001 hm1) ⟨78418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum002 (mem392 Elkies28.K28Z031.datum002 hm2) ⟨78419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146755

namespace Row146756
local instance : Fact (Nat.Prime 999043) := ⟨Elkies28.K28Z031.datum003.prime⟩
noncomputable def split : SplitData 999043 where
  t0 := Elkies28.K28Z031.datum003.translatedRoot
  t1 := Elkies28.K28Z031.datum004.translatedRoot
  t2 := Elkies28.K28Z031.datum005.translatedRoot
  exponent := Elkies28.K28Z031.datum003.exponent
  root0 := Elkies28.K28Z031.datum003.root
  root1 := Elkies28.K28Z031.datum004.root
  root2 := Elkies28.K28Z031.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78420, by decide⟩ ⟨78421, by decide⟩ ⟨78422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146756) = [(78420, 2), (78421, 2), (78422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum003 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum004 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum005 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum003 (mem392 Elkies28.K28Z031.datum003 hm0) ⟨78420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum004 (mem392 Elkies28.K28Z031.datum004 hm1) ⟨78421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum005 (mem392 Elkies28.K28Z031.datum005 hm2) ⟨78422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146756

namespace Row146757
local instance : Fact (Nat.Prime 999091) := ⟨Elkies28.K28Z031.datum008.prime⟩
noncomputable def split : SplitData 999091 where
  t0 := Elkies28.K28Z031.datum008.translatedRoot
  t1 := Elkies28.K28Z031.datum009.translatedRoot
  t2 := Elkies28.K28Z031.datum010.translatedRoot
  exponent := Elkies28.K28Z031.datum008.exponent
  root0 := Elkies28.K28Z031.datum008.root
  root1 := Elkies28.K28Z031.datum009.root
  root2 := Elkies28.K28Z031.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78425, by decide⟩ ⟨78426, by decide⟩ ⟨78427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146757) = [(78425, 2), (78426, 2), (78427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum008 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum009 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum010 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum008 (mem392 Elkies28.K28Z031.datum008 hm0) ⟨78425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum009 (mem392 Elkies28.K28Z031.datum009 hm1) ⟨78426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum010 (mem392 Elkies28.K28Z031.datum010 hm2) ⟨78427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146757

namespace Row146758
local instance : Fact (Nat.Prime 999101) := ⟨Elkies28.K28Z031.datum011.prime⟩
noncomputable def split : SplitData 999101 where
  t0 := Elkies28.K28Z031.datum011.translatedRoot
  t1 := Elkies28.K28Z031.datum012.translatedRoot
  t2 := Elkies28.K28Z031.datum013.translatedRoot
  exponent := Elkies28.K28Z031.datum011.exponent
  root0 := Elkies28.K28Z031.datum011.root
  root1 := Elkies28.K28Z031.datum012.root
  root2 := Elkies28.K28Z031.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78428, by decide⟩ ⟨78429, by decide⟩ ⟨78430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146758) = [(78428, 2), (78429, 2), (78430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum011 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum012 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum013 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum011 (mem392 Elkies28.K28Z031.datum011 hm0) ⟨78428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum012 (mem392 Elkies28.K28Z031.datum012 hm1) ⟨78429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum013 (mem392 Elkies28.K28Z031.datum013 hm2) ⟨78430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146758

namespace Row146759
local instance : Fact (Nat.Prime 999181) := ⟨Elkies28.K28Z031.datum017.prime⟩
noncomputable def split : SplitData 999181 where
  t0 := Elkies28.K28Z031.datum017.translatedRoot
  t1 := Elkies28.K28Z031.datum018.translatedRoot
  t2 := Elkies28.K28Z031.datum019.translatedRoot
  exponent := Elkies28.K28Z031.datum017.exponent
  root0 := Elkies28.K28Z031.datum017.root
  root1 := Elkies28.K28Z031.datum018.root
  root2 := Elkies28.K28Z031.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78434, by decide⟩ ⟨78435, by decide⟩ ⟨78436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146759) = [(78434, 2), (78435, 2), (78436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum017 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum018 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum019 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum017 (mem392 Elkies28.K28Z031.datum017 hm0) ⟨78434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum018 (mem392 Elkies28.K28Z031.datum018 hm1) ⟨78435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum019 (mem392 Elkies28.K28Z031.datum019 hm2) ⟨78436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146759

namespace Row146760
local instance : Fact (Nat.Prime 999221) := ⟨Elkies28.K28Z031.datum021.prime⟩
noncomputable def split : SplitData 999221 where
  t0 := Elkies28.K28Z031.datum021.translatedRoot
  t1 := Elkies28.K28Z031.datum022.translatedRoot
  t2 := Elkies28.K28Z031.datum023.translatedRoot
  exponent := Elkies28.K28Z031.datum021.exponent
  root0 := Elkies28.K28Z031.datum021.root
  root1 := Elkies28.K28Z031.datum022.root
  root2 := Elkies28.K28Z031.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78438, by decide⟩ ⟨78439, by decide⟩ ⟨78440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146760) = [(78438, 2), (78439, 2), (78440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum021 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum022 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum023 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum021 (mem392 Elkies28.K28Z031.datum021 hm0) ⟨78438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum022 (mem392 Elkies28.K28Z031.datum022 hm1) ⟨78439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum023 (mem392 Elkies28.K28Z031.datum023 hm2) ⟨78440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146760

namespace Row146761
local instance : Fact (Nat.Prime 999307) := ⟨Elkies28.K28Z031.datum024.prime⟩
noncomputable def split : SplitData 999307 where
  t0 := Elkies28.K28Z031.datum024.translatedRoot
  t1 := Elkies28.K28Z031.datum025.translatedRoot
  t2 := Elkies28.K28Z031.datum026.translatedRoot
  exponent := Elkies28.K28Z031.datum024.exponent
  root0 := Elkies28.K28Z031.datum024.root
  root1 := Elkies28.K28Z031.datum025.root
  root2 := Elkies28.K28Z031.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78441, by decide⟩ ⟨78442, by decide⟩ ⟨78443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146761) = [(78441, 2), (78442, 2), (78443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum024 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum025 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum026 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum024 (mem392 Elkies28.K28Z031.datum024 hm0) ⟨78441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum025 (mem392 Elkies28.K28Z031.datum025 hm1) ⟨78442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum026 (mem392 Elkies28.K28Z031.datum026 hm2) ⟨78443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146761

namespace Row146762
local instance : Fact (Nat.Prime 999541) := ⟨Elkies28.K28Z031.datum036.prime⟩
noncomputable def split : SplitData 999541 where
  t0 := Elkies28.K28Z031.datum036.translatedRoot
  t1 := Elkies28.K28Z031.datum037.translatedRoot
  t2 := Elkies28.K28Z031.datum038.translatedRoot
  exponent := Elkies28.K28Z031.datum036.exponent
  root0 := Elkies28.K28Z031.datum036.root
  root1 := Elkies28.K28Z031.datum037.root
  root2 := Elkies28.K28Z031.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78453, by decide⟩ ⟨78454, by decide⟩ ⟨78455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146762) = [(78453, 2), (78454, 2), (78455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum036 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum037 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum038 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum036 (mem392 Elkies28.K28Z031.datum036 hm0) ⟨78453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum037 (mem392 Elkies28.K28Z031.datum037 hm1) ⟨78454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum038 (mem392 Elkies28.K28Z031.datum038 hm2) ⟨78455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146762

namespace Row146763
local instance : Fact (Nat.Prime 999563) := ⟨Elkies28.K28Z031.datum040.prime⟩
noncomputable def split : SplitData 999563 where
  t0 := Elkies28.K28Z031.datum040.translatedRoot
  t1 := Elkies28.K28Z031.datum041.translatedRoot
  t2 := Elkies28.K28Z031.datum042.translatedRoot
  exponent := Elkies28.K28Z031.datum040.exponent
  root0 := Elkies28.K28Z031.datum040.root
  root1 := Elkies28.K28Z031.datum041.root
  root2 := Elkies28.K28Z031.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78457, by decide⟩ ⟨78458, by decide⟩ ⟨78459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146763) = [(78457, 2), (78458, 2), (78459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum040 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum041 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum042 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum040 (mem392 Elkies28.K28Z031.datum040 hm0) ⟨78457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum041 (mem392 Elkies28.K28Z031.datum041 hm1) ⟨78458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum042 (mem392 Elkies28.K28Z031.datum042 hm2) ⟨78459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146763

namespace Row146764
local instance : Fact (Nat.Prime 999611) := ⟨Elkies28.K28Z031.datum043.prime⟩
noncomputable def split : SplitData 999611 where
  t0 := Elkies28.K28Z031.datum043.translatedRoot
  t1 := Elkies28.K28Z031.datum044.translatedRoot
  t2 := Elkies28.K28Z031.datum045.translatedRoot
  exponent := Elkies28.K28Z031.datum043.exponent
  root0 := Elkies28.K28Z031.datum043.root
  root1 := Elkies28.K28Z031.datum044.root
  root2 := Elkies28.K28Z031.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78460, by decide⟩ ⟨78461, by decide⟩ ⟨78462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146764) = [(78460, 2), (78461, 2), (78462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum043 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum044 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum045 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum043 (mem392 Elkies28.K28Z031.datum043 hm0) ⟨78460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum044 (mem392 Elkies28.K28Z031.datum044 hm1) ⟨78461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum045 (mem392 Elkies28.K28Z031.datum045 hm2) ⟨78462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146764

namespace Row146765
local instance : Fact (Nat.Prime 999773) := ⟨Elkies28.K28Z031.datum053.prime⟩
noncomputable def split : SplitData 999773 where
  t0 := Elkies28.K28Z031.datum053.translatedRoot
  t1 := Elkies28.K28Z031.datum054.translatedRoot
  t2 := Elkies28.K28Z031.datum055.translatedRoot
  exponent := Elkies28.K28Z031.datum053.exponent
  root0 := Elkies28.K28Z031.datum053.root
  root1 := Elkies28.K28Z031.datum054.root
  root2 := Elkies28.K28Z031.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78470, by decide⟩ ⟨78471, by decide⟩ ⟨78472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146765) = [(78470, 2), (78471, 2), (78472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum053 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum054 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum055 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum053 (mem392 Elkies28.K28Z031.datum053 hm0) ⟨78470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum054 (mem392 Elkies28.K28Z031.datum054 hm1) ⟨78471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum055 (mem392 Elkies28.K28Z031.datum055 hm2) ⟨78472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146765

namespace Row146766
local instance : Fact (Nat.Prime 1000099) := ⟨Elkies28.K28Z031.datum064.prime⟩
noncomputable def split : SplitData 1000099 where
  t0 := Elkies28.K28Z031.datum064.translatedRoot
  t1 := Elkies28.K28Z031.datum065.translatedRoot
  t2 := Elkies28.K28Z031.datum066.translatedRoot
  exponent := Elkies28.K28Z031.datum064.exponent
  root0 := Elkies28.K28Z031.datum064.root
  root1 := Elkies28.K28Z031.datum065.root
  root2 := Elkies28.K28Z031.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78481, by decide⟩ ⟨78482, by decide⟩ ⟨78483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146766) = [(78481, 2), (78482, 2), (78483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum064 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum065 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum066 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum064 (mem392 Elkies28.K28Z031.datum064 hm0) ⟨78481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum065 (mem392 Elkies28.K28Z031.datum065 hm1) ⟨78482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum066 (mem392 Elkies28.K28Z031.datum066 hm2) ⟨78483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146766

namespace Row146767
local instance : Fact (Nat.Prime 1000193) := ⟨Elkies28.K28Z031.datum071.prime⟩
noncomputable def split : SplitData 1000193 where
  t0 := Elkies28.K28Z031.datum071.translatedRoot
  t1 := Elkies28.K28Z031.datum072.translatedRoot
  t2 := Elkies28.K28Z031.datum073.translatedRoot
  exponent := Elkies28.K28Z031.datum071.exponent
  root0 := Elkies28.K28Z031.datum071.root
  root1 := Elkies28.K28Z031.datum072.root
  root2 := Elkies28.K28Z031.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78488, by decide⟩ ⟨78489, by decide⟩ ⟨78490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146767) = [(78488, 2), (78489, 2), (78490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum071 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum072 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum073 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum071 (mem392 Elkies28.K28Z031.datum071 hm0) ⟨78488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum072 (mem392 Elkies28.K28Z031.datum072 hm1) ⟨78489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum073 (mem392 Elkies28.K28Z031.datum073 hm2) ⟨78490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146767

namespace Row146768
local instance : Fact (Nat.Prime 1000249) := ⟨Elkies28.K28Z031.datum078.prime⟩
noncomputable def split : SplitData 1000249 where
  t0 := Elkies28.K28Z031.datum078.translatedRoot
  t1 := Elkies28.K28Z031.datum079.translatedRoot
  t2 := Elkies28.K28Z031.datum080.translatedRoot
  exponent := Elkies28.K28Z031.datum078.exponent
  root0 := Elkies28.K28Z031.datum078.root
  root1 := Elkies28.K28Z031.datum079.root
  root2 := Elkies28.K28Z031.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78495, by decide⟩ ⟨78496, by decide⟩ ⟨78497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146768) = [(78495, 2), (78496, 2), (78497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum078 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum079 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum080 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum078 (mem392 Elkies28.K28Z031.datum078 hm0) ⟨78495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum079 (mem392 Elkies28.K28Z031.datum079 hm1) ⟨78496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum080 (mem392 Elkies28.K28Z031.datum080 hm2) ⟨78497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146768

namespace Row146769
local instance : Fact (Nat.Prime 1000333) := ⟨Elkies28.K28Z031.datum084.prime⟩
noncomputable def split : SplitData 1000333 where
  t0 := Elkies28.K28Z031.datum084.translatedRoot
  t1 := Elkies28.K28Z031.datum085.translatedRoot
  t2 := Elkies28.K28Z031.datum086.translatedRoot
  exponent := Elkies28.K28Z031.datum084.exponent
  root0 := Elkies28.K28Z031.datum084.root
  root1 := Elkies28.K28Z031.datum085.root
  root2 := Elkies28.K28Z031.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78501, by decide⟩ ⟨78502, by decide⟩ ⟨78503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146769) = [(78501, 2), (78502, 2), (78503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum084 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum085 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum086 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum084 (mem392 Elkies28.K28Z031.datum084 hm0) ⟨78501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum085 (mem392 Elkies28.K28Z031.datum085 hm1) ⟨78502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum086 (mem392 Elkies28.K28Z031.datum086 hm2) ⟨78503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146769

namespace Row146770
local instance : Fact (Nat.Prime 1000397) := ⟨Elkies28.K28Z031.datum089.prime⟩
noncomputable def split : SplitData 1000397 where
  t0 := Elkies28.K28Z031.datum089.translatedRoot
  t1 := Elkies28.K28Z031.datum090.translatedRoot
  t2 := Elkies28.K28Z031.datum091.translatedRoot
  exponent := Elkies28.K28Z031.datum089.exponent
  root0 := Elkies28.K28Z031.datum089.root
  root1 := Elkies28.K28Z031.datum090.root
  root2 := Elkies28.K28Z031.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78506, by decide⟩ ⟨78507, by decide⟩ ⟨78508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146770) = [(78506, 2), (78507, 2), (78508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum089 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum090 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum091 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum089 (mem392 Elkies28.K28Z031.datum089 hm0) ⟨78506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum090 (mem392 Elkies28.K28Z031.datum090 hm1) ⟨78507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum091 (mem392 Elkies28.K28Z031.datum091 hm2) ⟨78508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146770

namespace Row146771
local instance : Fact (Nat.Prime 1000793) := ⟨Elkies28.K28Z031.datum107.prime⟩
noncomputable def split : SplitData 1000793 where
  t0 := Elkies28.K28Z031.datum107.translatedRoot
  t1 := Elkies28.K28Z031.datum108.translatedRoot
  t2 := Elkies28.K28Z031.datum109.translatedRoot
  exponent := Elkies28.K28Z031.datum107.exponent
  root0 := Elkies28.K28Z031.datum107.root
  root1 := Elkies28.K28Z031.datum108.root
  root2 := Elkies28.K28Z031.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78524, by decide⟩ ⟨78525, by decide⟩ ⟨78526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146771) = [(78524, 2), (78525, 2), (78526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum107 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum108 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum109 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum107 (mem392 Elkies28.K28Z031.datum107 hm0) ⟨78524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum108 (mem392 Elkies28.K28Z031.datum108 hm1) ⟨78525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum109 (mem392 Elkies28.K28Z031.datum109 hm2) ⟨78526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146771

namespace Row146772
local instance : Fact (Nat.Prime 1000849) := ⟨Elkies28.K28Z031.datum112.prime⟩
noncomputable def split : SplitData 1000849 where
  t0 := Elkies28.K28Z031.datum112.translatedRoot
  t1 := Elkies28.K28Z031.datum113.translatedRoot
  t2 := Elkies28.K28Z031.datum114.translatedRoot
  exponent := Elkies28.K28Z031.datum112.exponent
  root0 := Elkies28.K28Z031.datum112.root
  root1 := Elkies28.K28Z031.datum113.root
  root2 := Elkies28.K28Z031.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78529, by decide⟩ ⟨78530, by decide⟩ ⟨78531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146772) = [(78529, 2), (78530, 2), (78531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum112 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum113 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum114 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum112 (mem392 Elkies28.K28Z031.datum112 hm0) ⟨78529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum113 (mem392 Elkies28.K28Z031.datum113 hm1) ⟨78530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum114 (mem392 Elkies28.K28Z031.datum114 hm2) ⟨78531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146772

namespace Row146773
local instance : Fact (Nat.Prime 1000859) := ⟨Elkies28.K28Z031.datum115.prime⟩
noncomputable def split : SplitData 1000859 where
  t0 := Elkies28.K28Z031.datum115.translatedRoot
  t1 := Elkies28.K28Z031.datum116.translatedRoot
  t2 := Elkies28.K28Z031.datum117.translatedRoot
  exponent := Elkies28.K28Z031.datum115.exponent
  root0 := Elkies28.K28Z031.datum115.root
  root1 := Elkies28.K28Z031.datum116.root
  root2 := Elkies28.K28Z031.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78532, by decide⟩ ⟨78533, by decide⟩ ⟨78534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146773) = [(78532, 2), (78533, 2), (78534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum115 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum116 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum117 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum115 (mem392 Elkies28.K28Z031.datum115 hm0) ⟨78532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum116 (mem392 Elkies28.K28Z031.datum116 hm1) ⟨78533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum117 (mem392 Elkies28.K28Z031.datum117 hm2) ⟨78534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146773

namespace Row146774
local instance : Fact (Nat.Prime 1001003) := ⟨Elkies28.K28Z031.datum124.prime⟩
noncomputable def split : SplitData 1001003 where
  t0 := Elkies28.K28Z031.datum124.translatedRoot
  t1 := Elkies28.K28Z031.datum125.translatedRoot
  t2 := Elkies28.K28Z031.datum126.translatedRoot
  exponent := Elkies28.K28Z031.datum124.exponent
  root0 := Elkies28.K28Z031.datum124.root
  root1 := Elkies28.K28Z031.datum125.root
  root2 := Elkies28.K28Z031.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78541, by decide⟩ ⟨78542, by decide⟩ ⟨78543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146774) = [(78541, 2), (78542, 2), (78543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum124 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum125 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum126 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum124 (mem392 Elkies28.K28Z031.datum124 hm0) ⟨78541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum125 (mem392 Elkies28.K28Z031.datum125 hm1) ⟨78542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum126 (mem392 Elkies28.K28Z031.datum126 hm2) ⟨78543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146774

namespace Row146775
local instance : Fact (Nat.Prime 1001087) := ⟨Elkies28.K28Z031.datum130.prime⟩
noncomputable def split : SplitData 1001087 where
  t0 := Elkies28.K28Z031.datum130.translatedRoot
  t1 := Elkies28.K28Z031.datum131.translatedRoot
  t2 := Elkies28.K28Z031.datum132.translatedRoot
  exponent := Elkies28.K28Z031.datum130.exponent
  root0 := Elkies28.K28Z031.datum130.root
  root1 := Elkies28.K28Z031.datum131.root
  root2 := Elkies28.K28Z031.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78547, by decide⟩ ⟨78548, by decide⟩ ⟨78549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146775) = [(78547, 2), (78548, 2), (78549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum130 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum131 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum132 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum130 (mem392 Elkies28.K28Z031.datum130 hm0) ⟨78547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum131 (mem392 Elkies28.K28Z031.datum131 hm1) ⟨78548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum132 (mem392 Elkies28.K28Z031.datum132 hm2) ⟨78549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146775

namespace Row146776
local instance : Fact (Nat.Prime 1001153) := ⟨Elkies28.K28Z031.datum134.prime⟩
noncomputable def split : SplitData 1001153 where
  t0 := Elkies28.K28Z031.datum134.translatedRoot
  t1 := Elkies28.K28Z031.datum135.translatedRoot
  t2 := Elkies28.K28Z031.datum136.translatedRoot
  exponent := Elkies28.K28Z031.datum134.exponent
  root0 := Elkies28.K28Z031.datum134.root
  root1 := Elkies28.K28Z031.datum135.root
  root2 := Elkies28.K28Z031.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78551, by decide⟩ ⟨78552, by decide⟩ ⟨78553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146776) = [(78551, 2), (78552, 2), (78553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum134 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum135 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum136 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum134 (mem392 Elkies28.K28Z031.datum134 hm0) ⟨78551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum135 (mem392 Elkies28.K28Z031.datum135 hm1) ⟨78552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum136 (mem392 Elkies28.K28Z031.datum136 hm2) ⟨78553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146776

namespace Row146777
local instance : Fact (Nat.Prime 1001197) := ⟨Elkies28.K28Z031.datum140.prime⟩
noncomputable def split : SplitData 1001197 where
  t0 := Elkies28.K28Z031.datum140.translatedRoot
  t1 := Elkies28.K28Z031.datum141.translatedRoot
  t2 := Elkies28.K28Z031.datum142.translatedRoot
  exponent := Elkies28.K28Z031.datum140.exponent
  root0 := Elkies28.K28Z031.datum140.root
  root1 := Elkies28.K28Z031.datum141.root
  root2 := Elkies28.K28Z031.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78557, by decide⟩ ⟨78558, by decide⟩ ⟨78559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146777) = [(78557, 2), (78558, 2), (78559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum140 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum141 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum142 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum140 (mem392 Elkies28.K28Z031.datum140 hm0) ⟨78557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum141 (mem392 Elkies28.K28Z031.datum141 hm1) ⟨78558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum142 (mem392 Elkies28.K28Z031.datum142 hm2) ⟨78559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146777

namespace Row146778
local instance : Fact (Nat.Prime 1001219) := ⟨Elkies28.K28Z031.datum143.prime⟩
noncomputable def split : SplitData 1001219 where
  t0 := Elkies28.K28Z031.datum143.translatedRoot
  t1 := Elkies28.K28Z031.datum144.translatedRoot
  t2 := Elkies28.K28Z031.datum145.translatedRoot
  exponent := Elkies28.K28Z031.datum143.exponent
  root0 := Elkies28.K28Z031.datum143.root
  root1 := Elkies28.K28Z031.datum144.root
  root2 := Elkies28.K28Z031.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78560, by decide⟩ ⟨78561, by decide⟩ ⟨78562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146778) = [(78560, 2), (78561, 2), (78562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum143 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum144 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum145 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum143 (mem392 Elkies28.K28Z031.datum143 hm0) ⟨78560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum144 (mem392 Elkies28.K28Z031.datum144 hm1) ⟨78561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum145 (mem392 Elkies28.K28Z031.datum145 hm2) ⟨78562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146778

namespace Row146779
local instance : Fact (Nat.Prime 1001291) := ⟨Elkies28.K28Z031.datum146.prime⟩
noncomputable def split : SplitData 1001291 where
  t0 := Elkies28.K28Z031.datum146.translatedRoot
  t1 := Elkies28.K28Z031.datum147.translatedRoot
  t2 := Elkies28.K28Z031.datum148.translatedRoot
  exponent := Elkies28.K28Z031.datum146.exponent
  root0 := Elkies28.K28Z031.datum146.root
  root1 := Elkies28.K28Z031.datum147.root
  root2 := Elkies28.K28Z031.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78563, by decide⟩ ⟨78564, by decide⟩ ⟨78565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146779) = [(78563, 2), (78564, 2), (78565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum146 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum147 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum148 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum146 (mem392 Elkies28.K28Z031.datum146 hm0) ⟨78563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum147 (mem392 Elkies28.K28Z031.datum147 hm1) ⟨78564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum148 (mem392 Elkies28.K28Z031.datum148 hm2) ⟨78565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146779

namespace Row146780
local instance : Fact (Nat.Prime 1001353) := ⟨Elkies28.K28Z031.datum154.prime⟩
noncomputable def split : SplitData 1001353 where
  t0 := Elkies28.K28Z031.datum154.translatedRoot
  t1 := Elkies28.K28Z031.datum155.translatedRoot
  t2 := Elkies28.K28Z031.datum156.translatedRoot
  exponent := Elkies28.K28Z031.datum154.exponent
  root0 := Elkies28.K28Z031.datum154.root
  root1 := Elkies28.K28Z031.datum155.root
  root2 := Elkies28.K28Z031.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78571, by decide⟩ ⟨78572, by decide⟩ ⟨78573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146780) = [(78571, 2), (78572, 2), (78573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum154 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum155 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum156 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum154 (mem392 Elkies28.K28Z031.datum154 hm0) ⟨78571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum155 (mem392 Elkies28.K28Z031.datum155 hm1) ⟨78572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum156 (mem392 Elkies28.K28Z031.datum156 hm2) ⟨78573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146780

namespace Row146781
local instance : Fact (Nat.Prime 1001411) := ⟨Elkies28.K28Z031.datum161.prime⟩
noncomputable def split : SplitData 1001411 where
  t0 := Elkies28.K28Z031.datum161.translatedRoot
  t1 := Elkies28.K28Z031.datum162.translatedRoot
  t2 := Elkies28.K28Z031.datum163.translatedRoot
  exponent := Elkies28.K28Z031.datum161.exponent
  root0 := Elkies28.K28Z031.datum161.root
  root1 := Elkies28.K28Z031.datum162.root
  root2 := Elkies28.K28Z031.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78578, by decide⟩ ⟨78579, by decide⟩ ⟨78580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146781) = [(78578, 2), (78579, 2), (78580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum161 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum162 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum163 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum161 (mem392 Elkies28.K28Z031.datum161 hm0) ⟨78578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum162 (mem392 Elkies28.K28Z031.datum162 hm1) ⟨78579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum163 (mem392 Elkies28.K28Z031.datum163 hm2) ⟨78580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146781

namespace Row146782
local instance : Fact (Nat.Prime 1001491) := ⟨Elkies28.K28Z031.datum166.prime⟩
noncomputable def split : SplitData 1001491 where
  t0 := Elkies28.K28Z031.datum166.translatedRoot
  t1 := Elkies28.K28Z031.datum167.translatedRoot
  t2 := Elkies28.K28Z031.datum168.translatedRoot
  exponent := Elkies28.K28Z031.datum166.exponent
  root0 := Elkies28.K28Z031.datum166.root
  root1 := Elkies28.K28Z031.datum167.root
  root2 := Elkies28.K28Z031.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78583, by decide⟩ ⟨78584, by decide⟩ ⟨78585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146782) = [(78583, 2), (78584, 2), (78585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum166 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum167 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum168 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum166 (mem392 Elkies28.K28Z031.datum166 hm0) ⟨78583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum167 (mem392 Elkies28.K28Z031.datum167 hm1) ⟨78584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum168 (mem392 Elkies28.K28Z031.datum168 hm2) ⟨78585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146782

namespace Row146783
local instance : Fact (Nat.Prime 1001551) := ⟨Elkies28.K28Z031.datum169.prime⟩
noncomputable def split : SplitData 1001551 where
  t0 := Elkies28.K28Z031.datum169.translatedRoot
  t1 := Elkies28.K28Z031.datum170.translatedRoot
  t2 := Elkies28.K28Z031.datum171.translatedRoot
  exponent := Elkies28.K28Z031.datum169.exponent
  root0 := Elkies28.K28Z031.datum169.root
  root1 := Elkies28.K28Z031.datum170.root
  root2 := Elkies28.K28Z031.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78586, by decide⟩ ⟨78587, by decide⟩ ⟨78588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146783) = [(78586, 2), (78587, 2), (78588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum169 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum170 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum171 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum169 (mem392 Elkies28.K28Z031.datum169 hm0) ⟨78586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum170 (mem392 Elkies28.K28Z031.datum170 hm1) ⟨78587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum171 (mem392 Elkies28.K28Z031.datum171 hm2) ⟨78588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146783

namespace Row146784
local instance : Fact (Nat.Prime 1001587) := ⟨Elkies28.K28Z031.datum173.prime⟩
noncomputable def split : SplitData 1001587 where
  t0 := Elkies28.K28Z031.datum173.translatedRoot
  t1 := Elkies28.K28Z031.datum174.translatedRoot
  t2 := Elkies28.K28Z031.datum175.translatedRoot
  exponent := Elkies28.K28Z031.datum173.exponent
  root0 := Elkies28.K28Z031.datum173.root
  root1 := Elkies28.K28Z031.datum174.root
  root2 := Elkies28.K28Z031.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78590, by decide⟩ ⟨78591, by decide⟩ ⟨78592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146784) = [(78590, 2), (78591, 2), (78592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum173 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum174 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum175 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum173 (mem392 Elkies28.K28Z031.datum173 hm0) ⟨78590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum174 (mem392 Elkies28.K28Z031.datum174 hm1) ⟨78591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum175 (mem392 Elkies28.K28Z031.datum175 hm2) ⟨78592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146784

namespace Row146785
local instance : Fact (Nat.Prime 1001593) := ⟨Elkies28.K28Z031.datum176.prime⟩
noncomputable def split : SplitData 1001593 where
  t0 := Elkies28.K28Z031.datum176.translatedRoot
  t1 := Elkies28.K28Z031.datum177.translatedRoot
  t2 := Elkies28.K28Z031.datum178.translatedRoot
  exponent := Elkies28.K28Z031.datum176.exponent
  root0 := Elkies28.K28Z031.datum176.root
  root1 := Elkies28.K28Z031.datum177.root
  root2 := Elkies28.K28Z031.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78593, by decide⟩ ⟨78594, by decide⟩ ⟨78595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146785) = [(78593, 2), (78594, 2), (78595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum176 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum177 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum178 ∈ Elkies28.K28C392.rawData := by simp [Elkies28.K28C392.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum176 (mem392 Elkies28.K28Z031.datum176 hm0) ⟨78593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum177 (mem392 Elkies28.K28Z031.datum177 hm1) ⟨78594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum178 (mem392 Elkies28.K28Z031.datum178 hm2) ⟨78595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146785

namespace Row146786
local instance : Fact (Nat.Prime 1001683) := ⟨Elkies28.K28Z031.datum183.prime⟩
noncomputable def split : SplitData 1001683 where
  t0 := Elkies28.K28Z031.datum183.translatedRoot
  t1 := Elkies28.K28Z031.datum184.translatedRoot
  t2 := Elkies28.K28Z031.datum185.translatedRoot
  exponent := Elkies28.K28Z031.datum183.exponent
  root0 := Elkies28.K28Z031.datum183.root
  root1 := Elkies28.K28Z031.datum184.root
  root2 := Elkies28.K28Z031.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78600, by decide⟩ ⟨78601, by decide⟩ ⟨78602, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146786) = [(78600, 2), (78601, 2), (78602, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum183 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum184 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum185 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum183 (mem393 Elkies28.K28Z031.datum183 hm0) ⟨78600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum184 (mem393 Elkies28.K28Z031.datum184 hm1) ⟨78601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum185 (mem393 Elkies28.K28Z031.datum185 hm2) ⟨78602, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146786

namespace Row146787
local instance : Fact (Nat.Prime 1001743) := ⟨Elkies28.K28Z031.datum187.prime⟩
noncomputable def split : SplitData 1001743 where
  t0 := Elkies28.K28Z031.datum187.translatedRoot
  t1 := Elkies28.K28Z031.datum188.translatedRoot
  t2 := Elkies28.K28Z031.datum189.translatedRoot
  exponent := Elkies28.K28Z031.datum187.exponent
  root0 := Elkies28.K28Z031.datum187.root
  root1 := Elkies28.K28Z031.datum188.root
  root2 := Elkies28.K28Z031.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78604, by decide⟩ ⟨78605, by decide⟩ ⟨78606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146787) = [(78604, 2), (78605, 2), (78606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum187 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum188 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum189 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum187 (mem393 Elkies28.K28Z031.datum187 hm0) ⟨78604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum188 (mem393 Elkies28.K28Z031.datum188 hm1) ⟨78605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum189 (mem393 Elkies28.K28Z031.datum189 hm2) ⟨78606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146787

namespace Row146788
local instance : Fact (Nat.Prime 1001797) := ⟨Elkies28.K28Z031.datum191.prime⟩
noncomputable def split : SplitData 1001797 where
  t0 := Elkies28.K28Z031.datum191.translatedRoot
  t1 := Elkies28.K28Z031.datum192.translatedRoot
  t2 := Elkies28.K28Z031.datum193.translatedRoot
  exponent := Elkies28.K28Z031.datum191.exponent
  root0 := Elkies28.K28Z031.datum191.root
  root1 := Elkies28.K28Z031.datum192.root
  root2 := Elkies28.K28Z031.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78608, by decide⟩ ⟨78609, by decide⟩ ⟨78610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146788) = [(78608, 2), (78609, 2), (78610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum191 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum192 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum193 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum191 (mem393 Elkies28.K28Z031.datum191 hm0) ⟨78608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum192 (mem393 Elkies28.K28Z031.datum192 hm1) ⟨78609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum193 (mem393 Elkies28.K28Z031.datum193 hm2) ⟨78610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146788

namespace Row146789
local instance : Fact (Nat.Prime 1001821) := ⟨Elkies28.K28Z031.datum196.prime⟩
noncomputable def split : SplitData 1001821 where
  t0 := Elkies28.K28Z031.datum196.translatedRoot
  t1 := Elkies28.K28Z031.datum197.translatedRoot
  t2 := Elkies28.K28Z031.datum198.translatedRoot
  exponent := Elkies28.K28Z031.datum196.exponent
  root0 := Elkies28.K28Z031.datum196.root
  root1 := Elkies28.K28Z031.datum197.root
  root2 := Elkies28.K28Z031.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78613, by decide⟩ ⟨78614, by decide⟩ ⟨78615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146789) = [(78613, 2), (78614, 2), (78615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum196 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum197 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum198 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum196 (mem393 Elkies28.K28Z031.datum196 hm0) ⟨78613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum197 (mem393 Elkies28.K28Z031.datum197 hm1) ⟨78614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum198 (mem393 Elkies28.K28Z031.datum198 hm2) ⟨78615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146789

namespace Row146790
local instance : Fact (Nat.Prime 1001933) := ⟨Elkies28.K28Z031.datum201.prime⟩
noncomputable def split : SplitData 1001933 where
  t0 := Elkies28.K28Z031.datum201.translatedRoot
  t1 := Elkies28.K28Z031.datum202.translatedRoot
  t2 := Elkies28.K28Z031.datum203.translatedRoot
  exponent := Elkies28.K28Z031.datum201.exponent
  root0 := Elkies28.K28Z031.datum201.root
  root1 := Elkies28.K28Z031.datum202.root
  root2 := Elkies28.K28Z031.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78618, by decide⟩ ⟨78619, by decide⟩ ⟨78620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146790) = [(78618, 2), (78619, 2), (78620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum201 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum202 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum203 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum201 (mem393 Elkies28.K28Z031.datum201 hm0) ⟨78618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum202 (mem393 Elkies28.K28Z031.datum202 hm1) ⟨78619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum203 (mem393 Elkies28.K28Z031.datum203 hm2) ⟨78620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146790

namespace Row146791
local instance : Fact (Nat.Prime 1001983) := ⟨Elkies28.K28Z031.datum207.prime⟩
noncomputable def split : SplitData 1001983 where
  t0 := Elkies28.K28Z031.datum207.translatedRoot
  t1 := Elkies28.K28Z031.datum208.translatedRoot
  t2 := Elkies28.K28Z031.datum209.translatedRoot
  exponent := Elkies28.K28Z031.datum207.exponent
  root0 := Elkies28.K28Z031.datum207.root
  root1 := Elkies28.K28Z031.datum208.root
  root2 := Elkies28.K28Z031.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78624, by decide⟩ ⟨78625, by decide⟩ ⟨78626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146791) = [(78624, 2), (78625, 2), (78626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum207 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum208 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum209 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum207 (mem393 Elkies28.K28Z031.datum207 hm0) ⟨78624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum208 (mem393 Elkies28.K28Z031.datum208 hm1) ⟨78625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum209 (mem393 Elkies28.K28Z031.datum209 hm2) ⟨78626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146791

namespace Row146792
local instance : Fact (Nat.Prime 1002263) := ⟨Elkies28.K28Z031.datum223.prime⟩
noncomputable def split : SplitData 1002263 where
  t0 := Elkies28.K28Z031.datum223.translatedRoot
  t1 := Elkies28.K28Z031.datum224.translatedRoot
  t2 := Elkies28.K28Z031.datum225.translatedRoot
  exponent := Elkies28.K28Z031.datum223.exponent
  root0 := Elkies28.K28Z031.datum223.root
  root1 := Elkies28.K28Z031.datum224.root
  root2 := Elkies28.K28Z031.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78640, by decide⟩ ⟨78641, by decide⟩ ⟨78642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146792) = [(78640, 2), (78641, 2), (78642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum223 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum224 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum225 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum223 (mem393 Elkies28.K28Z031.datum223 hm0) ⟨78640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum224 (mem393 Elkies28.K28Z031.datum224 hm1) ⟨78641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum225 (mem393 Elkies28.K28Z031.datum225 hm2) ⟨78642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146792

namespace Row146793
local instance : Fact (Nat.Prime 1002359) := ⟨Elkies28.K28Z031.datum229.prime⟩
noncomputable def split : SplitData 1002359 where
  t0 := Elkies28.K28Z031.datum229.translatedRoot
  t1 := Elkies28.K28Z031.datum230.translatedRoot
  t2 := Elkies28.K28Z031.datum231.translatedRoot
  exponent := Elkies28.K28Z031.datum229.exponent
  root0 := Elkies28.K28Z031.datum229.root
  root1 := Elkies28.K28Z031.datum230.root
  root2 := Elkies28.K28Z031.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78646, by decide⟩ ⟨78647, by decide⟩ ⟨78648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146793) = [(78646, 2), (78647, 2), (78648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum229 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum230 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum231 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum229 (mem393 Elkies28.K28Z031.datum229 hm0) ⟨78646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum230 (mem393 Elkies28.K28Z031.datum230 hm1) ⟨78647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum231 (mem393 Elkies28.K28Z031.datum231 hm2) ⟨78648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146793

namespace Row146794
local instance : Fact (Nat.Prime 1002377) := ⟨Elkies28.K28Z031.datum233.prime⟩
noncomputable def split : SplitData 1002377 where
  t0 := Elkies28.K28Z031.datum233.translatedRoot
  t1 := Elkies28.K28Z031.datum234.translatedRoot
  t2 := Elkies28.K28Z031.datum235.translatedRoot
  exponent := Elkies28.K28Z031.datum233.exponent
  root0 := Elkies28.K28Z031.datum233.root
  root1 := Elkies28.K28Z031.datum234.root
  root2 := Elkies28.K28Z031.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78650, by decide⟩ ⟨78651, by decide⟩ ⟨78652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146794) = [(78650, 2), (78651, 2), (78652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum233 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum234 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum235 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum233 (mem393 Elkies28.K28Z031.datum233 hm0) ⟨78650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum234 (mem393 Elkies28.K28Z031.datum234 hm1) ⟨78651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum235 (mem393 Elkies28.K28Z031.datum235 hm2) ⟨78652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146794

namespace Row146795
local instance : Fact (Nat.Prime 1002583) := ⟨Elkies28.K28Z031.datum244.prime⟩
noncomputable def split : SplitData 1002583 where
  t0 := Elkies28.K28Z031.datum244.translatedRoot
  t1 := Elkies28.K28Z031.datum245.translatedRoot
  t2 := Elkies28.K28Z031.datum246.translatedRoot
  exponent := Elkies28.K28Z031.datum244.exponent
  root0 := Elkies28.K28Z031.datum244.root
  root1 := Elkies28.K28Z031.datum245.root
  root2 := Elkies28.K28Z031.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78661, by decide⟩ ⟨78662, by decide⟩ ⟨78663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146795) = [(78661, 2), (78662, 2), (78663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum244 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum245 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum246 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum244 (mem393 Elkies28.K28Z031.datum244 hm0) ⟨78661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum245 (mem393 Elkies28.K28Z031.datum245 hm1) ⟨78662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum246 (mem393 Elkies28.K28Z031.datum246 hm2) ⟨78663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146795

namespace Row146796
local instance : Fact (Nat.Prime 1002787) := ⟨Elkies28.K28Z031.datum252.prime⟩
noncomputable def split : SplitData 1002787 where
  t0 := Elkies28.K28Z031.datum252.translatedRoot
  t1 := Elkies28.K28Z031.datum253.translatedRoot
  t2 := Elkies28.K28Z031.datum254.translatedRoot
  exponent := Elkies28.K28Z031.datum252.exponent
  root0 := Elkies28.K28Z031.datum252.root
  root1 := Elkies28.K28Z031.datum253.root
  root2 := Elkies28.K28Z031.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78669, by decide⟩ ⟨78670, by decide⟩ ⟨78671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146796) = [(78669, 2), (78670, 2), (78671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum252 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum253 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum254 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum252 (mem393 Elkies28.K28Z031.datum252 hm0) ⟨78669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum253 (mem393 Elkies28.K28Z031.datum253 hm1) ⟨78670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum254 (mem393 Elkies28.K28Z031.datum254 hm2) ⟨78671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146796

namespace Row146797
local instance : Fact (Nat.Prime 1002863) := ⟨Elkies28.K28Z031.datum259.prime⟩
noncomputable def split : SplitData 1002863 where
  t0 := Elkies28.K28Z031.datum259.translatedRoot
  t1 := Elkies28.K28Z031.datum260.translatedRoot
  t2 := Elkies28.K28Z031.datum261.translatedRoot
  exponent := Elkies28.K28Z031.datum259.exponent
  root0 := Elkies28.K28Z031.datum259.root
  root1 := Elkies28.K28Z031.datum260.root
  root2 := Elkies28.K28Z031.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78676, by decide⟩ ⟨78677, by decide⟩ ⟨78678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146797) = [(78676, 2), (78677, 2), (78678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum259 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum260 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum261 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum259 (mem393 Elkies28.K28Z031.datum259 hm0) ⟨78676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum260 (mem393 Elkies28.K28Z031.datum260 hm1) ⟨78677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum261 (mem393 Elkies28.K28Z031.datum261 hm2) ⟨78678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146797

namespace Row146798
local instance : Fact (Nat.Prime 1002871) := ⟨Elkies28.K28Z031.datum262.prime⟩
noncomputable def split : SplitData 1002871 where
  t0 := Elkies28.K28Z031.datum262.translatedRoot
  t1 := Elkies28.K28Z031.datum263.translatedRoot
  t2 := Elkies28.K28Z031.datum264.translatedRoot
  exponent := Elkies28.K28Z031.datum262.exponent
  root0 := Elkies28.K28Z031.datum262.root
  root1 := Elkies28.K28Z031.datum263.root
  root2 := Elkies28.K28Z031.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78679, by decide⟩ ⟨78680, by decide⟩ ⟨78681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146798) = [(78679, 2), (78680, 2), (78681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum262 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum263 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum264 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum262 (mem393 Elkies28.K28Z031.datum262 hm0) ⟨78679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum263 (mem393 Elkies28.K28Z031.datum263 hm1) ⟨78680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum264 (mem393 Elkies28.K28Z031.datum264 hm2) ⟨78681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146798

namespace Row146799
local instance : Fact (Nat.Prime 1003201) := ⟨Elkies28.K28Z031.datum278.prime⟩
noncomputable def split : SplitData 1003201 where
  t0 := Elkies28.K28Z031.datum278.translatedRoot
  t1 := Elkies28.K28Z031.datum279.translatedRoot
  t2 := Elkies28.K28Z031.datum280.translatedRoot
  exponent := Elkies28.K28Z031.datum278.exponent
  root0 := Elkies28.K28Z031.datum278.root
  root1 := Elkies28.K28Z031.datum279.root
  root2 := Elkies28.K28Z031.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78695, by decide⟩ ⟨78696, by decide⟩ ⟨78697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146799) = [(78695, 2), (78696, 2), (78697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum278 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum279 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum280 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum278 (mem393 Elkies28.K28Z031.datum278 hm0) ⟨78695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum279 (mem393 Elkies28.K28Z031.datum279 hm1) ⟨78696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum280 (mem393 Elkies28.K28Z031.datum280 hm2) ⟨78697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146799

namespace Row146800
local instance : Fact (Nat.Prime 1003259) := ⟨Elkies28.K28Z031.datum282.prime⟩
noncomputable def split : SplitData 1003259 where
  t0 := Elkies28.K28Z031.datum282.translatedRoot
  t1 := Elkies28.K28Z031.datum283.translatedRoot
  t2 := Elkies28.K28Z031.datum284.translatedRoot
  exponent := Elkies28.K28Z031.datum282.exponent
  root0 := Elkies28.K28Z031.datum282.root
  root1 := Elkies28.K28Z031.datum283.root
  root2 := Elkies28.K28Z031.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78699, by decide⟩ ⟨78700, by decide⟩ ⟨78701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146800) = [(78699, 2), (78700, 2), (78701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum282 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum283 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum284 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum282 (mem393 Elkies28.K28Z031.datum282 hm0) ⟨78699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum283 (mem393 Elkies28.K28Z031.datum283 hm1) ⟨78700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum284 (mem393 Elkies28.K28Z031.datum284 hm2) ⟨78701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146800

namespace Row146801
local instance : Fact (Nat.Prime 1003273) := ⟨Elkies28.K28Z031.datum285.prime⟩
noncomputable def split : SplitData 1003273 where
  t0 := Elkies28.K28Z031.datum285.translatedRoot
  t1 := Elkies28.K28Z031.datum286.translatedRoot
  t2 := Elkies28.K28Z031.datum287.translatedRoot
  exponent := Elkies28.K28Z031.datum285.exponent
  root0 := Elkies28.K28Z031.datum285.root
  root1 := Elkies28.K28Z031.datum286.root
  root2 := Elkies28.K28Z031.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78702, by decide⟩ ⟨78703, by decide⟩ ⟨78704, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146801) = [(78702, 2), (78703, 2), (78704, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum285 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum286 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum287 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum285 (mem393 Elkies28.K28Z031.datum285 hm0) ⟨78702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum286 (mem393 Elkies28.K28Z031.datum286 hm1) ⟨78703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum287 (mem393 Elkies28.K28Z031.datum287 hm2) ⟨78704, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146801

namespace Row146802
local instance : Fact (Nat.Prime 1003279) := ⟨Elkies28.K28Z031.datum288.prime⟩
noncomputable def split : SplitData 1003279 where
  t0 := Elkies28.K28Z031.datum288.translatedRoot
  t1 := Elkies28.K28Z031.datum289.translatedRoot
  t2 := Elkies28.K28Z031.datum290.translatedRoot
  exponent := Elkies28.K28Z031.datum288.exponent
  root0 := Elkies28.K28Z031.datum288.root
  root1 := Elkies28.K28Z031.datum289.root
  root2 := Elkies28.K28Z031.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78705, by decide⟩ ⟨78706, by decide⟩ ⟨78707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146802) = [(78705, 2), (78706, 2), (78707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum288 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum289 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum290 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum288 (mem393 Elkies28.K28Z031.datum288 hm0) ⟨78705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum289 (mem393 Elkies28.K28Z031.datum289 hm1) ⟨78706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum290 (mem393 Elkies28.K28Z031.datum290 hm2) ⟨78707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146802

namespace Row146803
local instance : Fact (Nat.Prime 1003367) := ⟨Elkies28.K28Z031.datum294.prime⟩
noncomputable def split : SplitData 1003367 where
  t0 := Elkies28.K28Z031.datum294.translatedRoot
  t1 := Elkies28.K28Z031.datum295.translatedRoot
  t2 := Elkies28.K28Z031.datum296.translatedRoot
  exponent := Elkies28.K28Z031.datum294.exponent
  root0 := Elkies28.K28Z031.datum294.root
  root1 := Elkies28.K28Z031.datum295.root
  root2 := Elkies28.K28Z031.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78711, by decide⟩ ⟨78712, by decide⟩ ⟨78713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146803) = [(78711, 2), (78712, 2), (78713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum294 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum295 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum296 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum294 (mem393 Elkies28.K28Z031.datum294 hm0) ⟨78711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum295 (mem393 Elkies28.K28Z031.datum295 hm1) ⟨78712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum296 (mem393 Elkies28.K28Z031.datum296 hm2) ⟨78713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146803

namespace Row146804
local instance : Fact (Nat.Prime 1003543) := ⟨Elkies28.K28Z031.datum304.prime⟩
noncomputable def split : SplitData 1003543 where
  t0 := Elkies28.K28Z031.datum304.translatedRoot
  t1 := Elkies28.K28Z031.datum305.translatedRoot
  t2 := Elkies28.K28Z031.datum306.translatedRoot
  exponent := Elkies28.K28Z031.datum304.exponent
  root0 := Elkies28.K28Z031.datum304.root
  root1 := Elkies28.K28Z031.datum305.root
  root2 := Elkies28.K28Z031.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78721, by decide⟩ ⟨78722, by decide⟩ ⟨78723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146804) = [(78721, 2), (78722, 2), (78723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum304 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum305 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum306 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum304 (mem393 Elkies28.K28Z031.datum304 hm0) ⟨78721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum305 (mem393 Elkies28.K28Z031.datum305 hm1) ⟨78722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum306 (mem393 Elkies28.K28Z031.datum306 hm2) ⟨78723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146804

namespace Row146805
local instance : Fact (Nat.Prime 1003627) := ⟨Elkies28.K28Z031.datum309.prime⟩
noncomputable def split : SplitData 1003627 where
  t0 := Elkies28.K28Z031.datum309.translatedRoot
  t1 := Elkies28.K28Z031.datum310.translatedRoot
  t2 := Elkies28.K28Z031.datum311.translatedRoot
  exponent := Elkies28.K28Z031.datum309.exponent
  root0 := Elkies28.K28Z031.datum309.root
  root1 := Elkies28.K28Z031.datum310.root
  root2 := Elkies28.K28Z031.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78726, by decide⟩ ⟨78727, by decide⟩ ⟨78728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146805) = [(78726, 2), (78727, 2), (78728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum309 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum310 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum311 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum309 (mem393 Elkies28.K28Z031.datum309 hm0) ⟨78726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum310 (mem393 Elkies28.K28Z031.datum310 hm1) ⟨78727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum311 (mem393 Elkies28.K28Z031.datum311 hm2) ⟨78728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146805

namespace Row146806
local instance : Fact (Nat.Prime 1003631) := ⟨Elkies28.K28Z031.datum312.prime⟩
noncomputable def split : SplitData 1003631 where
  t0 := Elkies28.K28Z031.datum312.translatedRoot
  t1 := Elkies28.K28Z031.datum313.translatedRoot
  t2 := Elkies28.K28Z031.datum314.translatedRoot
  exponent := Elkies28.K28Z031.datum312.exponent
  root0 := Elkies28.K28Z031.datum312.root
  root1 := Elkies28.K28Z031.datum313.root
  root2 := Elkies28.K28Z031.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78729, by decide⟩ ⟨78730, by decide⟩ ⟨78731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146806) = [(78729, 2), (78730, 2), (78731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum312 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum313 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum314 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum312 (mem393 Elkies28.K28Z031.datum312 hm0) ⟨78729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum313 (mem393 Elkies28.K28Z031.datum313 hm1) ⟨78730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum314 (mem393 Elkies28.K28Z031.datum314 hm2) ⟨78731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146806

namespace Row146807
local instance : Fact (Nat.Prime 1003729) := ⟨Elkies28.K28Z031.datum318.prime⟩
noncomputable def split : SplitData 1003729 where
  t0 := Elkies28.K28Z031.datum318.translatedRoot
  t1 := Elkies28.K28Z031.datum319.translatedRoot
  t2 := Elkies28.K28Z031.datum320.translatedRoot
  exponent := Elkies28.K28Z031.datum318.exponent
  root0 := Elkies28.K28Z031.datum318.root
  root1 := Elkies28.K28Z031.datum319.root
  root2 := Elkies28.K28Z031.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78735, by decide⟩ ⟨78736, by decide⟩ ⟨78737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146807) = [(78735, 2), (78736, 2), (78737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum318 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum319 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum320 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum318 (mem393 Elkies28.K28Z031.datum318 hm0) ⟨78735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum319 (mem393 Elkies28.K28Z031.datum319 hm1) ⟨78736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum320 (mem393 Elkies28.K28Z031.datum320 hm2) ⟨78737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146807

namespace Row146808
local instance : Fact (Nat.Prime 1003757) := ⟨Elkies28.K28Z031.datum324.prime⟩
noncomputable def split : SplitData 1003757 where
  t0 := Elkies28.K28Z031.datum324.translatedRoot
  t1 := Elkies28.K28Z031.datum325.translatedRoot
  t2 := Elkies28.K28Z031.datum326.translatedRoot
  exponent := Elkies28.K28Z031.datum324.exponent
  root0 := Elkies28.K28Z031.datum324.root
  root1 := Elkies28.K28Z031.datum325.root
  root2 := Elkies28.K28Z031.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78741, by decide⟩ ⟨78742, by decide⟩ ⟨78743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146808) = [(78741, 2), (78742, 2), (78743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum324 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum325 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum326 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum324 (mem393 Elkies28.K28Z031.datum324 hm0) ⟨78741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum325 (mem393 Elkies28.K28Z031.datum325 hm1) ⟨78742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum326 (mem393 Elkies28.K28Z031.datum326 hm2) ⟨78743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146808

namespace Row146809
local instance : Fact (Nat.Prime 1003879) := ⟨Elkies28.K28Z031.datum330.prime⟩
noncomputable def split : SplitData 1003879 where
  t0 := Elkies28.K28Z031.datum330.translatedRoot
  t1 := Elkies28.K28Z031.datum331.translatedRoot
  t2 := Elkies28.K28Z031.datum332.translatedRoot
  exponent := Elkies28.K28Z031.datum330.exponent
  root0 := Elkies28.K28Z031.datum330.root
  root1 := Elkies28.K28Z031.datum331.root
  root2 := Elkies28.K28Z031.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78747, by decide⟩ ⟨78748, by decide⟩ ⟨78749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146809) = [(78747, 2), (78748, 2), (78749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum330 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum331 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum332 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum330 (mem393 Elkies28.K28Z031.datum330 hm0) ⟨78747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum331 (mem393 Elkies28.K28Z031.datum331 hm1) ⟨78748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum332 (mem393 Elkies28.K28Z031.datum332 hm2) ⟨78749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146809

namespace Row146810
local instance : Fact (Nat.Prime 1003963) := ⟨Elkies28.K28Z031.datum338.prime⟩
noncomputable def split : SplitData 1003963 where
  t0 := Elkies28.K28Z031.datum338.translatedRoot
  t1 := Elkies28.K28Z031.datum339.translatedRoot
  t2 := Elkies28.K28Z031.datum340.translatedRoot
  exponent := Elkies28.K28Z031.datum338.exponent
  root0 := Elkies28.K28Z031.datum338.root
  root1 := Elkies28.K28Z031.datum339.root
  root2 := Elkies28.K28Z031.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78755, by decide⟩ ⟨78756, by decide⟩ ⟨78757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146810) = [(78755, 2), (78756, 2), (78757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum338 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum339 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum340 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum338 (mem393 Elkies28.K28Z031.datum338 hm0) ⟨78755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum339 (mem393 Elkies28.K28Z031.datum339 hm1) ⟨78756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum340 (mem393 Elkies28.K28Z031.datum340 hm2) ⟨78757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146810

namespace Row146811
local instance : Fact (Nat.Prime 1004027) := ⟨Elkies28.K28Z031.datum341.prime⟩
noncomputable def split : SplitData 1004027 where
  t0 := Elkies28.K28Z031.datum341.translatedRoot
  t1 := Elkies28.K28Z031.datum342.translatedRoot
  t2 := Elkies28.K28Z031.datum343.translatedRoot
  exponent := Elkies28.K28Z031.datum341.exponent
  root0 := Elkies28.K28Z031.datum341.root
  root1 := Elkies28.K28Z031.datum342.root
  root2 := Elkies28.K28Z031.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78758, by decide⟩ ⟨78759, by decide⟩ ⟨78760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146811) = [(78758, 2), (78759, 2), (78760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum341 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum342 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum343 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum341 (mem393 Elkies28.K28Z031.datum341 hm0) ⟨78758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum342 (mem393 Elkies28.K28Z031.datum342 hm1) ⟨78759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum343 (mem393 Elkies28.K28Z031.datum343 hm2) ⟨78760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146811

namespace Row146812
local instance : Fact (Nat.Prime 1004287) := ⟨Elkies28.K28Z031.datum351.prime⟩
noncomputable def split : SplitData 1004287 where
  t0 := Elkies28.K28Z031.datum351.translatedRoot
  t1 := Elkies28.K28Z031.datum352.translatedRoot
  t2 := Elkies28.K28Z031.datum353.translatedRoot
  exponent := Elkies28.K28Z031.datum351.exponent
  root0 := Elkies28.K28Z031.datum351.root
  root1 := Elkies28.K28Z031.datum352.root
  root2 := Elkies28.K28Z031.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78768, by decide⟩ ⟨78769, by decide⟩ ⟨78770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146812) = [(78768, 2), (78769, 2), (78770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum351 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum352 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum353 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum351 (mem393 Elkies28.K28Z031.datum351 hm0) ⟨78768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum352 (mem393 Elkies28.K28Z031.datum352 hm1) ⟨78769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum353 (mem393 Elkies28.K28Z031.datum353 hm2) ⟨78770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146812

namespace Row146813
local instance : Fact (Nat.Prime 1004323) := ⟨Elkies28.K28Z031.datum357.prime⟩
noncomputable def split : SplitData 1004323 where
  t0 := Elkies28.K28Z031.datum357.translatedRoot
  t1 := Elkies28.K28Z031.datum358.translatedRoot
  t2 := Elkies28.K28Z031.datum359.translatedRoot
  exponent := Elkies28.K28Z031.datum357.exponent
  root0 := Elkies28.K28Z031.datum357.root
  root1 := Elkies28.K28Z031.datum358.root
  root2 := Elkies28.K28Z031.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78774, by decide⟩ ⟨78775, by decide⟩ ⟨78776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146813) = [(78774, 2), (78775, 2), (78776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum357 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum358 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum359 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum357 (mem393 Elkies28.K28Z031.datum357 hm0) ⟨78774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum358 (mem393 Elkies28.K28Z031.datum358 hm1) ⟨78775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum359 (mem393 Elkies28.K28Z031.datum359 hm2) ⟨78776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146813

namespace Row146814
local instance : Fact (Nat.Prime 1004363) := ⟨Elkies28.K28Z031.datum360.prime⟩
noncomputable def split : SplitData 1004363 where
  t0 := Elkies28.K28Z031.datum360.translatedRoot
  t1 := Elkies28.K28Z031.datum361.translatedRoot
  t2 := Elkies28.K28Z031.datum362.translatedRoot
  exponent := Elkies28.K28Z031.datum360.exponent
  root0 := Elkies28.K28Z031.datum360.root
  root1 := Elkies28.K28Z031.datum361.root
  root2 := Elkies28.K28Z031.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78777, by decide⟩ ⟨78778, by decide⟩ ⟨78779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146814) = [(78777, 2), (78778, 2), (78779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum360 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum361 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum362 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum360 (mem393 Elkies28.K28Z031.datum360 hm0) ⟨78777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum361 (mem393 Elkies28.K28Z031.datum361 hm1) ⟨78778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum362 (mem393 Elkies28.K28Z031.datum362 hm2) ⟨78779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146814

namespace Row146815
local instance : Fact (Nat.Prime 1004371) := ⟨Elkies28.K28Z031.datum363.prime⟩
noncomputable def split : SplitData 1004371 where
  t0 := Elkies28.K28Z031.datum363.translatedRoot
  t1 := Elkies28.K28Z031.datum364.translatedRoot
  t2 := Elkies28.K28Z031.datum365.translatedRoot
  exponent := Elkies28.K28Z031.datum363.exponent
  root0 := Elkies28.K28Z031.datum363.root
  root1 := Elkies28.K28Z031.datum364.root
  root2 := Elkies28.K28Z031.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78780, by decide⟩ ⟨78781, by decide⟩ ⟨78782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146815) = [(78780, 2), (78781, 2), (78782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum363 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum364 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum365 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum363 (mem393 Elkies28.K28Z031.datum363 hm0) ⟨78780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum364 (mem393 Elkies28.K28Z031.datum364 hm1) ⟨78781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum365 (mem393 Elkies28.K28Z031.datum365 hm2) ⟨78782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146815

namespace Row146816
local instance : Fact (Nat.Prime 1004401) := ⟨Elkies28.K28Z031.datum366.prime⟩
noncomputable def split : SplitData 1004401 where
  t0 := Elkies28.K28Z031.datum366.translatedRoot
  t1 := Elkies28.K28Z031.datum367.translatedRoot
  t2 := Elkies28.K28Z031.datum368.translatedRoot
  exponent := Elkies28.K28Z031.datum366.exponent
  root0 := Elkies28.K28Z031.datum366.root
  root1 := Elkies28.K28Z031.datum367.root
  root2 := Elkies28.K28Z031.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78783, by decide⟩ ⟨78784, by decide⟩ ⟨78785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146816) = [(78783, 2), (78784, 2), (78785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum366 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum367 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum368 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum366 (mem393 Elkies28.K28Z031.datum366 hm0) ⟨78783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum367 (mem393 Elkies28.K28Z031.datum367 hm1) ⟨78784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum368 (mem393 Elkies28.K28Z031.datum368 hm2) ⟨78785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146816

namespace Row146817
local instance : Fact (Nat.Prime 1004651) := ⟨Elkies28.K28Z031.datum374.prime⟩
noncomputable def split : SplitData 1004651 where
  t0 := Elkies28.K28Z031.datum374.translatedRoot
  t1 := Elkies28.K28Z031.datum375.translatedRoot
  t2 := Elkies28.K28Z031.datum376.translatedRoot
  exponent := Elkies28.K28Z031.datum374.exponent
  root0 := Elkies28.K28Z031.datum374.root
  root1 := Elkies28.K28Z031.datum375.root
  root2 := Elkies28.K28Z031.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78791, by decide⟩ ⟨78792, by decide⟩ ⟨78793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146817) = [(78791, 2), (78792, 2), (78793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum374 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum375 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum376 ∈ Elkies28.K28C393.rawData := by simp [Elkies28.K28C393.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum374 (mem393 Elkies28.K28Z031.datum374 hm0) ⟨78791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum375 (mem393 Elkies28.K28Z031.datum375 hm1) ⟨78792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum376 (mem393 Elkies28.K28Z031.datum376 hm2) ⟨78793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146817

namespace Row146818
local instance : Fact (Nat.Prime 1004761) := ⟨Elkies28.K28Z031.datum385.prime⟩
noncomputable def split : SplitData 1004761 where
  t0 := Elkies28.K28Z031.datum385.translatedRoot
  t1 := Elkies28.K28Z031.datum386.translatedRoot
  t2 := Elkies28.K28Z031.datum387.translatedRoot
  exponent := Elkies28.K28Z031.datum385.exponent
  root0 := Elkies28.K28Z031.datum385.root
  root1 := Elkies28.K28Z031.datum386.root
  root2 := Elkies28.K28Z031.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78802, by decide⟩ ⟨78803, by decide⟩ ⟨78804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146818) = [(78802, 2), (78803, 2), (78804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum385 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum386 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum387 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum385 (mem394 Elkies28.K28Z031.datum385 hm0) ⟨78802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum386 (mem394 Elkies28.K28Z031.datum386 hm1) ⟨78803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum387 (mem394 Elkies28.K28Z031.datum387 hm2) ⟨78804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146818

namespace Row146819
local instance : Fact (Nat.Prime 1004903) := ⟨Elkies28.K28Z031.datum389.prime⟩
noncomputable def split : SplitData 1004903 where
  t0 := Elkies28.K28Z031.datum389.translatedRoot
  t1 := Elkies28.K28Z031.datum390.translatedRoot
  t2 := Elkies28.K28Z031.datum391.translatedRoot
  exponent := Elkies28.K28Z031.datum389.exponent
  root0 := Elkies28.K28Z031.datum389.root
  root1 := Elkies28.K28Z031.datum390.root
  root2 := Elkies28.K28Z031.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78806, by decide⟩ ⟨78807, by decide⟩ ⟨78808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146819) = [(78806, 2), (78807, 2), (78808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum389 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum390 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum391 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum389 (mem394 Elkies28.K28Z031.datum389 hm0) ⟨78806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum390 (mem394 Elkies28.K28Z031.datum390 hm1) ⟨78807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum391 (mem394 Elkies28.K28Z031.datum391 hm2) ⟨78808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146819

namespace Row146820
local instance : Fact (Nat.Prime 1005019) := ⟨Elkies28.K28Z031.datum397.prime⟩
noncomputable def split : SplitData 1005019 where
  t0 := Elkies28.K28Z031.datum397.translatedRoot
  t1 := Elkies28.K28Z031.datum398.translatedRoot
  t2 := Elkies28.K28Z031.datum399.translatedRoot
  exponent := Elkies28.K28Z031.datum397.exponent
  root0 := Elkies28.K28Z031.datum397.root
  root1 := Elkies28.K28Z031.datum398.root
  root2 := Elkies28.K28Z031.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78814, by decide⟩ ⟨78815, by decide⟩ ⟨78816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146820) = [(78814, 2), (78815, 2), (78816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum397 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum398 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum399 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum397 (mem394 Elkies28.K28Z031.datum397 hm0) ⟨78814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum398 (mem394 Elkies28.K28Z031.datum398 hm1) ⟨78815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum399 (mem394 Elkies28.K28Z031.datum399 hm2) ⟨78816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146820

namespace Row146821
local instance : Fact (Nat.Prime 1005049) := ⟨Elkies28.K28Z031.datum401.prime⟩
noncomputable def split : SplitData 1005049 where
  t0 := Elkies28.K28Z031.datum401.translatedRoot
  t1 := Elkies28.K28Z031.datum402.translatedRoot
  t2 := Elkies28.K28Z031.datum403.translatedRoot
  exponent := Elkies28.K28Z031.datum401.exponent
  root0 := Elkies28.K28Z031.datum401.root
  root1 := Elkies28.K28Z031.datum402.root
  root2 := Elkies28.K28Z031.datum403.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78818, by decide⟩ ⟨78819, by decide⟩ ⟨78820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146821) = [(78818, 2), (78819, 2), (78820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum401 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum402 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum403 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum401 (mem394 Elkies28.K28Z031.datum401 hm0) ⟨78818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum402 (mem394 Elkies28.K28Z031.datum402 hm1) ⟨78819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum403 (mem394 Elkies28.K28Z031.datum403 hm2) ⟨78820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146821

namespace Row146822
local instance : Fact (Nat.Prime 1005071) := ⟨Elkies28.K28Z031.datum404.prime⟩
noncomputable def split : SplitData 1005071 where
  t0 := Elkies28.K28Z031.datum404.translatedRoot
  t1 := Elkies28.K28Z031.datum405.translatedRoot
  t2 := Elkies28.K28Z031.datum406.translatedRoot
  exponent := Elkies28.K28Z031.datum404.exponent
  root0 := Elkies28.K28Z031.datum404.root
  root1 := Elkies28.K28Z031.datum405.root
  root2 := Elkies28.K28Z031.datum406.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78821, by decide⟩ ⟨78822, by decide⟩ ⟨78823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146822) = [(78821, 2), (78822, 2), (78823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum404 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum405 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum406 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum404 (mem394 Elkies28.K28Z031.datum404 hm0) ⟨78821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum405 (mem394 Elkies28.K28Z031.datum405 hm1) ⟨78822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum406 (mem394 Elkies28.K28Z031.datum406 hm2) ⟨78823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146822

namespace Row146823
local instance : Fact (Nat.Prime 1005239) := ⟨Elkies28.K28Z031.datum416.prime⟩
noncomputable def split : SplitData 1005239 where
  t0 := Elkies28.K28Z031.datum416.translatedRoot
  t1 := Elkies28.K28Z031.datum417.translatedRoot
  t2 := Elkies28.K28Z031.datum418.translatedRoot
  exponent := Elkies28.K28Z031.datum416.exponent
  root0 := Elkies28.K28Z031.datum416.root
  root1 := Elkies28.K28Z031.datum417.root
  root2 := Elkies28.K28Z031.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78833, by decide⟩ ⟨78834, by decide⟩ ⟨78835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146823) = [(78833, 2), (78834, 2), (78835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum416 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum417 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum418 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum416 (mem394 Elkies28.K28Z031.datum416 hm0) ⟨78833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum417 (mem394 Elkies28.K28Z031.datum417 hm1) ⟨78834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum418 (mem394 Elkies28.K28Z031.datum418 hm2) ⟨78835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146823

namespace Row146824
local instance : Fact (Nat.Prime 1005481) := ⟨Elkies28.K28Z031.datum428.prime⟩
noncomputable def split : SplitData 1005481 where
  t0 := Elkies28.K28Z031.datum428.translatedRoot
  t1 := Elkies28.K28Z031.datum429.translatedRoot
  t2 := Elkies28.K28Z031.datum430.translatedRoot
  exponent := Elkies28.K28Z031.datum428.exponent
  root0 := Elkies28.K28Z031.datum428.root
  root1 := Elkies28.K28Z031.datum429.root
  root2 := Elkies28.K28Z031.datum430.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78845, by decide⟩ ⟨78846, by decide⟩ ⟨78847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146824) = [(78845, 2), (78846, 2), (78847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum428 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum429 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum430 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum428 (mem394 Elkies28.K28Z031.datum428 hm0) ⟨78845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum429 (mem394 Elkies28.K28Z031.datum429 hm1) ⟨78846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum430 (mem394 Elkies28.K28Z031.datum430 hm2) ⟨78847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146824

namespace Row146825
local instance : Fact (Nat.Prime 1005527) := ⟨Elkies28.K28Z031.datum431.prime⟩
noncomputable def split : SplitData 1005527 where
  t0 := Elkies28.K28Z031.datum431.translatedRoot
  t1 := Elkies28.K28Z031.datum432.translatedRoot
  t2 := Elkies28.K28Z031.datum433.translatedRoot
  exponent := Elkies28.K28Z031.datum431.exponent
  root0 := Elkies28.K28Z031.datum431.root
  root1 := Elkies28.K28Z031.datum432.root
  root2 := Elkies28.K28Z031.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78848, by decide⟩ ⟨78849, by decide⟩ ⟨78850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146825) = [(78848, 2), (78849, 2), (78850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum431 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum432 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum433 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum431 (mem394 Elkies28.K28Z031.datum431 hm0) ⟨78848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum432 (mem394 Elkies28.K28Z031.datum432 hm1) ⟨78849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum433 (mem394 Elkies28.K28Z031.datum433 hm2) ⟨78850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146825

namespace Row146826
local instance : Fact (Nat.Prime 1005619) := ⟨Elkies28.K28Z031.datum437.prime⟩
noncomputable def split : SplitData 1005619 where
  t0 := Elkies28.K28Z031.datum437.translatedRoot
  t1 := Elkies28.K28Z031.datum438.translatedRoot
  t2 := Elkies28.K28Z031.datum439.translatedRoot
  exponent := Elkies28.K28Z031.datum437.exponent
  root0 := Elkies28.K28Z031.datum437.root
  root1 := Elkies28.K28Z031.datum438.root
  root2 := Elkies28.K28Z031.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78854, by decide⟩ ⟨78855, by decide⟩ ⟨78856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146826) = [(78854, 2), (78855, 2), (78856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum437 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum438 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum439 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum437 (mem394 Elkies28.K28Z031.datum437 hm0) ⟨78854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum438 (mem394 Elkies28.K28Z031.datum438 hm1) ⟨78855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum439 (mem394 Elkies28.K28Z031.datum439 hm2) ⟨78856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146826

namespace Row146827
local instance : Fact (Nat.Prime 1005637) := ⟨Elkies28.K28Z031.datum440.prime⟩
noncomputable def split : SplitData 1005637 where
  t0 := Elkies28.K28Z031.datum440.translatedRoot
  t1 := Elkies28.K28Z031.datum441.translatedRoot
  t2 := Elkies28.K28Z031.datum442.translatedRoot
  exponent := Elkies28.K28Z031.datum440.exponent
  root0 := Elkies28.K28Z031.datum440.root
  root1 := Elkies28.K28Z031.datum441.root
  root2 := Elkies28.K28Z031.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78857, by decide⟩ ⟨78858, by decide⟩ ⟨78859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146827) = [(78857, 2), (78858, 2), (78859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum440 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum441 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum442 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum440 (mem394 Elkies28.K28Z031.datum440 hm0) ⟨78857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum441 (mem394 Elkies28.K28Z031.datum441 hm1) ⟨78858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum442 (mem394 Elkies28.K28Z031.datum442 hm2) ⟨78859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146827

namespace Row146828
local instance : Fact (Nat.Prime 1005647) := ⟨Elkies28.K28Z031.datum444.prime⟩
noncomputable def split : SplitData 1005647 where
  t0 := Elkies28.K28Z031.datum444.translatedRoot
  t1 := Elkies28.K28Z031.datum445.translatedRoot
  t2 := Elkies28.K28Z031.datum446.translatedRoot
  exponent := Elkies28.K28Z031.datum444.exponent
  root0 := Elkies28.K28Z031.datum444.root
  root1 := Elkies28.K28Z031.datum445.root
  root2 := Elkies28.K28Z031.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78861, by decide⟩ ⟨78862, by decide⟩ ⟨78863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146828) = [(78861, 2), (78862, 2), (78863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum444 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum445 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum446 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum444 (mem394 Elkies28.K28Z031.datum444 hm0) ⟨78861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum445 (mem394 Elkies28.K28Z031.datum445 hm1) ⟨78862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum446 (mem394 Elkies28.K28Z031.datum446 hm2) ⟨78863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146828

namespace Row146829
local instance : Fact (Nat.Prime 1005661) := ⟨Elkies28.K28Z031.datum447.prime⟩
noncomputable def split : SplitData 1005661 where
  t0 := Elkies28.K28Z031.datum447.translatedRoot
  t1 := Elkies28.K28Z031.datum448.translatedRoot
  t2 := Elkies28.K28Z031.datum449.translatedRoot
  exponent := Elkies28.K28Z031.datum447.exponent
  root0 := Elkies28.K28Z031.datum447.root
  root1 := Elkies28.K28Z031.datum448.root
  root2 := Elkies28.K28Z031.datum449.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78864, by decide⟩ ⟨78865, by decide⟩ ⟨78866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146829) = [(78864, 2), (78865, 2), (78866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum447 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum448 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum449 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum447 (mem394 Elkies28.K28Z031.datum447 hm0) ⟨78864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum448 (mem394 Elkies28.K28Z031.datum448 hm1) ⟨78865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum449 (mem394 Elkies28.K28Z031.datum449 hm2) ⟨78866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146829

namespace Row146830
local instance : Fact (Nat.Prime 1005761) := ⟨Elkies28.K28Z031.datum454.prime⟩
noncomputable def split : SplitData 1005761 where
  t0 := Elkies28.K28Z031.datum454.translatedRoot
  t1 := Elkies28.K28Z031.datum455.translatedRoot
  t2 := Elkies28.K28Z031.datum456.translatedRoot
  exponent := Elkies28.K28Z031.datum454.exponent
  root0 := Elkies28.K28Z031.datum454.root
  root1 := Elkies28.K28Z031.datum455.root
  root2 := Elkies28.K28Z031.datum456.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78871, by decide⟩ ⟨78872, by decide⟩ ⟨78873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146830) = [(78871, 2), (78872, 2), (78873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum454 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum455 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum456 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum454 (mem394 Elkies28.K28Z031.datum454 hm0) ⟨78871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum455 (mem394 Elkies28.K28Z031.datum455 hm1) ⟨78872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum456 (mem394 Elkies28.K28Z031.datum456 hm2) ⟨78873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146830

namespace Row146831
local instance : Fact (Nat.Prime 1006219) := ⟨Elkies28.K28Z031.datum476.prime⟩
noncomputable def split : SplitData 1006219 where
  t0 := Elkies28.K28Z031.datum476.translatedRoot
  t1 := Elkies28.K28Z031.datum477.translatedRoot
  t2 := Elkies28.K28Z031.datum478.translatedRoot
  exponent := Elkies28.K28Z031.datum476.exponent
  root0 := Elkies28.K28Z031.datum476.root
  root1 := Elkies28.K28Z031.datum477.root
  root2 := Elkies28.K28Z031.datum478.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78893, by decide⟩ ⟨78894, by decide⟩ ⟨78895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146831) = [(78893, 2), (78894, 2), (78895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum476 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum477 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum478 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum476 (mem394 Elkies28.K28Z031.datum476 hm0) ⟨78893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum477 (mem394 Elkies28.K28Z031.datum477 hm1) ⟨78894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum478 (mem394 Elkies28.K28Z031.datum478 hm2) ⟨78895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146831

namespace Row146832
local instance : Fact (Nat.Prime 1006253) := ⟨Elkies28.K28Z031.datum482.prime⟩
noncomputable def split : SplitData 1006253 where
  t0 := Elkies28.K28Z031.datum482.translatedRoot
  t1 := Elkies28.K28Z031.datum483.translatedRoot
  t2 := Elkies28.K28Z031.datum484.translatedRoot
  exponent := Elkies28.K28Z031.datum482.exponent
  root0 := Elkies28.K28Z031.datum482.root
  root1 := Elkies28.K28Z031.datum483.root
  root2 := Elkies28.K28Z031.datum484.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78899, by decide⟩ ⟨78900, by decide⟩ ⟨78901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146832) = [(78899, 2), (78900, 2), (78901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum482 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum483 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum484 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum482 (mem394 Elkies28.K28Z031.datum482 hm0) ⟨78899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum483 (mem394 Elkies28.K28Z031.datum483 hm1) ⟨78900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum484 (mem394 Elkies28.K28Z031.datum484 hm2) ⟨78901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146832

namespace Row146833
local instance : Fact (Nat.Prime 1006279) := ⟨Elkies28.K28Z031.datum485.prime⟩
noncomputable def split : SplitData 1006279 where
  t0 := Elkies28.K28Z031.datum485.translatedRoot
  t1 := Elkies28.K28Z031.datum486.translatedRoot
  t2 := Elkies28.K28Z031.datum487.translatedRoot
  exponent := Elkies28.K28Z031.datum485.exponent
  root0 := Elkies28.K28Z031.datum485.root
  root1 := Elkies28.K28Z031.datum486.root
  root2 := Elkies28.K28Z031.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78902, by decide⟩ ⟨78903, by decide⟩ ⟨78904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146833) = [(78902, 2), (78903, 2), (78904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum485 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum486 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum487 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum485 (mem394 Elkies28.K28Z031.datum485 hm0) ⟨78902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum486 (mem394 Elkies28.K28Z031.datum486 hm1) ⟨78903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum487 (mem394 Elkies28.K28Z031.datum487 hm2) ⟨78904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146833

namespace Row146834
local instance : Fact (Nat.Prime 1006309) := ⟨Elkies28.K28Z031.datum490.prime⟩
noncomputable def split : SplitData 1006309 where
  t0 := Elkies28.K28Z031.datum490.translatedRoot
  t1 := Elkies28.K28Z031.datum491.translatedRoot
  t2 := Elkies28.K28Z031.datum492.translatedRoot
  exponent := Elkies28.K28Z031.datum490.exponent
  root0 := Elkies28.K28Z031.datum490.root
  root1 := Elkies28.K28Z031.datum491.root
  root2 := Elkies28.K28Z031.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78907, by decide⟩ ⟨78908, by decide⟩ ⟨78909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146834) = [(78907, 2), (78908, 2), (78909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum490 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum491 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum492 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum490 (mem394 Elkies28.K28Z031.datum490 hm0) ⟨78907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum491 (mem394 Elkies28.K28Z031.datum491 hm1) ⟨78908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum492 (mem394 Elkies28.K28Z031.datum492 hm2) ⟨78909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146834

namespace Row146835
local instance : Fact (Nat.Prime 1006351) := ⟨Elkies28.K28Z031.datum496.prime⟩
noncomputable def split : SplitData 1006351 where
  t0 := Elkies28.K28Z031.datum496.translatedRoot
  t1 := Elkies28.K28Z031.datum497.translatedRoot
  t2 := Elkies28.K28Z031.datum498.translatedRoot
  exponent := Elkies28.K28Z031.datum496.exponent
  root0 := Elkies28.K28Z031.datum496.root
  root1 := Elkies28.K28Z031.datum497.root
  root2 := Elkies28.K28Z031.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78913, by decide⟩ ⟨78914, by decide⟩ ⟨78915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146835) = [(78913, 2), (78914, 2), (78915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum496 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum497 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum498 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum496 (mem394 Elkies28.K28Z031.datum496 hm0) ⟨78913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum497 (mem394 Elkies28.K28Z031.datum497 hm1) ⟨78914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum498 (mem394 Elkies28.K28Z031.datum498 hm2) ⟨78915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146835

namespace Row146836
local instance : Fact (Nat.Prime 1006463) := ⟨Elkies28.K28Z031.datum501.prime⟩
noncomputable def split : SplitData 1006463 where
  t0 := Elkies28.K28Z031.datum501.translatedRoot
  t1 := Elkies28.K28Z031.datum502.translatedRoot
  t2 := Elkies28.K28Z031.datum503.translatedRoot
  exponent := Elkies28.K28Z031.datum501.exponent
  root0 := Elkies28.K28Z031.datum501.root
  root1 := Elkies28.K28Z031.datum502.root
  root2 := Elkies28.K28Z031.datum503.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78918, by decide⟩ ⟨78919, by decide⟩ ⟨78920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146836) = [(78918, 2), (78919, 2), (78920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum501 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum502 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum503 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum501 (mem394 Elkies28.K28Z031.datum501 hm0) ⟨78918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum502 (mem394 Elkies28.K28Z031.datum502 hm1) ⟨78919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum503 (mem394 Elkies28.K28Z031.datum503 hm2) ⟨78920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146836

namespace Row146837
local instance : Fact (Nat.Prime 1006507) := ⟨Elkies28.K28Z031.datum506.prime⟩
noncomputable def split : SplitData 1006507 where
  t0 := Elkies28.K28Z031.datum506.translatedRoot
  t1 := Elkies28.K28Z031.datum507.translatedRoot
  t2 := Elkies28.K28Z031.datum508.translatedRoot
  exponent := Elkies28.K28Z031.datum506.exponent
  root0 := Elkies28.K28Z031.datum506.root
  root1 := Elkies28.K28Z031.datum507.root
  root2 := Elkies28.K28Z031.datum508.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78923, by decide⟩ ⟨78924, by decide⟩ ⟨78925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146837) = [(78923, 2), (78924, 2), (78925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum506 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum507 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum508 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum506 (mem394 Elkies28.K28Z031.datum506 hm0) ⟨78923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum507 (mem394 Elkies28.K28Z031.datum507 hm1) ⟨78924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum508 (mem394 Elkies28.K28Z031.datum508 hm2) ⟨78925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146837

namespace Row146838
local instance : Fact (Nat.Prime 1006531) := ⟨Elkies28.K28Z031.datum510.prime⟩
noncomputable def split : SplitData 1006531 where
  t0 := Elkies28.K28Z031.datum510.translatedRoot
  t1 := Elkies28.K28Z031.datum511.translatedRoot
  t2 := Elkies28.K28Z031.datum512.translatedRoot
  exponent := Elkies28.K28Z031.datum510.exponent
  root0 := Elkies28.K28Z031.datum510.root
  root1 := Elkies28.K28Z031.datum511.root
  root2 := Elkies28.K28Z031.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78927, by decide⟩ ⟨78928, by decide⟩ ⟨78929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146838) = [(78927, 2), (78928, 2), (78929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum510 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum511 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum512 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum510 (mem394 Elkies28.K28Z031.datum510 hm0) ⟨78927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum511 (mem394 Elkies28.K28Z031.datum511 hm1) ⟨78928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum512 (mem394 Elkies28.K28Z031.datum512 hm2) ⟨78929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146838

namespace Row146839
local instance : Fact (Nat.Prime 1006543) := ⟨Elkies28.K28Z031.datum513.prime⟩
noncomputable def split : SplitData 1006543 where
  t0 := Elkies28.K28Z031.datum513.translatedRoot
  t1 := Elkies28.K28Z031.datum514.translatedRoot
  t2 := Elkies28.K28Z031.datum515.translatedRoot
  exponent := Elkies28.K28Z031.datum513.exponent
  root0 := Elkies28.K28Z031.datum513.root
  root1 := Elkies28.K28Z031.datum514.root
  root2 := Elkies28.K28Z031.datum515.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78930, by decide⟩ ⟨78931, by decide⟩ ⟨78932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146839) = [(78930, 2), (78931, 2), (78932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum513 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum514 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum515 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum513 (mem394 Elkies28.K28Z031.datum513 hm0) ⟨78930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum514 (mem394 Elkies28.K28Z031.datum514 hm1) ⟨78931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum515 (mem394 Elkies28.K28Z031.datum515 hm2) ⟨78932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146839

namespace Row146840
local instance : Fact (Nat.Prime 1006609) := ⟨Elkies28.K28Z031.datum519.prime⟩
noncomputable def split : SplitData 1006609 where
  t0 := Elkies28.K28Z031.datum519.translatedRoot
  t1 := Elkies28.K28Z031.datum520.translatedRoot
  t2 := Elkies28.K28Z031.datum521.translatedRoot
  exponent := Elkies28.K28Z031.datum519.exponent
  root0 := Elkies28.K28Z031.datum519.root
  root1 := Elkies28.K28Z031.datum520.root
  root2 := Elkies28.K28Z031.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78936, by decide⟩ ⟨78937, by decide⟩ ⟨78938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146840) = [(78936, 2), (78937, 2), (78938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum519 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum520 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum521 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum519 (mem394 Elkies28.K28Z031.datum519 hm0) ⟨78936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum520 (mem394 Elkies28.K28Z031.datum520 hm1) ⟨78937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum521 (mem394 Elkies28.K28Z031.datum521 hm2) ⟨78938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146840

namespace Row146841
local instance : Fact (Nat.Prime 1006751) := ⟨Elkies28.K28Z031.datum527.prime⟩
noncomputable def split : SplitData 1006751 where
  t0 := Elkies28.K28Z031.datum527.translatedRoot
  t1 := Elkies28.K28Z031.datum528.translatedRoot
  t2 := Elkies28.K28Z031.datum529.translatedRoot
  exponent := Elkies28.K28Z031.datum527.exponent
  root0 := Elkies28.K28Z031.datum527.root
  root1 := Elkies28.K28Z031.datum528.root
  root2 := Elkies28.K28Z031.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78944, by decide⟩ ⟨78945, by decide⟩ ⟨78946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146841) = [(78944, 2), (78945, 2), (78946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum527 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum528 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum529 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum527 (mem394 Elkies28.K28Z031.datum527 hm0) ⟨78944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum528 (mem394 Elkies28.K28Z031.datum528 hm1) ⟨78945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum529 (mem394 Elkies28.K28Z031.datum529 hm2) ⟨78946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146841

namespace Row146842
local instance : Fact (Nat.Prime 1006883) := ⟨Elkies28.K28Z031.datum537.prime⟩
noncomputable def split : SplitData 1006883 where
  t0 := Elkies28.K28Z031.datum537.translatedRoot
  t1 := Elkies28.K28Z031.datum538.translatedRoot
  t2 := Elkies28.K28Z031.datum539.translatedRoot
  exponent := Elkies28.K28Z031.datum537.exponent
  root0 := Elkies28.K28Z031.datum537.root
  root1 := Elkies28.K28Z031.datum538.root
  root2 := Elkies28.K28Z031.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78954, by decide⟩ ⟨78955, by decide⟩ ⟨78956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146842) = [(78954, 2), (78955, 2), (78956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum537 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum538 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum539 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum537 (mem394 Elkies28.K28Z031.datum537 hm0) ⟨78954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum538 (mem394 Elkies28.K28Z031.datum538 hm1) ⟨78955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum539 (mem394 Elkies28.K28Z031.datum539 hm2) ⟨78956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146842

namespace Row146843
local instance : Fact (Nat.Prime 1006949) := ⟨Elkies28.K28Z031.datum543.prime⟩
noncomputable def split : SplitData 1006949 where
  t0 := Elkies28.K28Z031.datum543.translatedRoot
  t1 := Elkies28.K28Z031.datum544.translatedRoot
  t2 := Elkies28.K28Z031.datum545.translatedRoot
  exponent := Elkies28.K28Z031.datum543.exponent
  root0 := Elkies28.K28Z031.datum543.root
  root1 := Elkies28.K28Z031.datum544.root
  root2 := Elkies28.K28Z031.datum545.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78960, by decide⟩ ⟨78961, by decide⟩ ⟨78962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146843) = [(78960, 2), (78961, 2), (78962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum543 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum544 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum545 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum543 (mem394 Elkies28.K28Z031.datum543 hm0) ⟨78960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum544 (mem394 Elkies28.K28Z031.datum544 hm1) ⟨78961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum545 (mem394 Elkies28.K28Z031.datum545 hm2) ⟨78962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146843

namespace Row146844
local instance : Fact (Nat.Prime 1006979) := ⟨Elkies28.K28Z031.datum546.prime⟩
noncomputable def split : SplitData 1006979 where
  t0 := Elkies28.K28Z031.datum546.translatedRoot
  t1 := Elkies28.K28Z031.datum547.translatedRoot
  t2 := Elkies28.K28Z031.datum548.translatedRoot
  exponent := Elkies28.K28Z031.datum546.exponent
  root0 := Elkies28.K28Z031.datum546.root
  root1 := Elkies28.K28Z031.datum547.root
  root2 := Elkies28.K28Z031.datum548.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78963, by decide⟩ ⟨78964, by decide⟩ ⟨78965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146844) = [(78963, 2), (78964, 2), (78965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum546 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum547 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum548 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum546 (mem394 Elkies28.K28Z031.datum546 hm0) ⟨78963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum547 (mem394 Elkies28.K28Z031.datum547 hm1) ⟨78964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum548 (mem394 Elkies28.K28Z031.datum548 hm2) ⟨78965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146844

namespace Row146845
local instance : Fact (Nat.Prime 1007119) := ⟨Elkies28.K28Z031.datum556.prime⟩
noncomputable def split : SplitData 1007119 where
  t0 := Elkies28.K28Z031.datum556.translatedRoot
  t1 := Elkies28.K28Z031.datum557.translatedRoot
  t2 := Elkies28.K28Z031.datum558.translatedRoot
  exponent := Elkies28.K28Z031.datum556.exponent
  root0 := Elkies28.K28Z031.datum556.root
  root1 := Elkies28.K28Z031.datum557.root
  root2 := Elkies28.K28Z031.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78973, by decide⟩ ⟨78974, by decide⟩ ⟨78975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146845) = [(78973, 2), (78974, 2), (78975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum556 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum557 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum558 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum556 (mem394 Elkies28.K28Z031.datum556 hm0) ⟨78973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum557 (mem394 Elkies28.K28Z031.datum557 hm1) ⟨78974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum558 (mem394 Elkies28.K28Z031.datum558 hm2) ⟨78975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146845

namespace Row146846
local instance : Fact (Nat.Prime 1007459) := ⟨Elkies28.K28Z031.datum571.prime⟩
noncomputable def split : SplitData 1007459 where
  t0 := Elkies28.K28Z031.datum571.translatedRoot
  t1 := Elkies28.K28Z031.datum572.translatedRoot
  t2 := Elkies28.K28Z031.datum573.translatedRoot
  exponent := Elkies28.K28Z031.datum571.exponent
  root0 := Elkies28.K28Z031.datum571.root
  root1 := Elkies28.K28Z031.datum572.root
  root2 := Elkies28.K28Z031.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78988, by decide⟩ ⟨78989, by decide⟩ ⟨78990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146846) = [(78988, 2), (78989, 2), (78990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum571 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum572 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum573 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum571 (mem394 Elkies28.K28Z031.datum571 hm0) ⟨78988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum572 (mem394 Elkies28.K28Z031.datum572 hm1) ⟨78989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum573 (mem394 Elkies28.K28Z031.datum573 hm2) ⟨78990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146846

namespace Row146847
local instance : Fact (Nat.Prime 1007683) := ⟨Elkies28.K28Z031.datum581.prime⟩
noncomputable def split : SplitData 1007683 where
  t0 := Elkies28.K28Z031.datum581.translatedRoot
  t1 := Elkies28.K28Z031.datum582.translatedRoot
  t2 := Elkies28.K28Z031.datum583.translatedRoot
  exponent := Elkies28.K28Z031.datum581.exponent
  root0 := Elkies28.K28Z031.datum581.root
  root1 := Elkies28.K28Z031.datum582.root
  root2 := Elkies28.K28Z031.datum583.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨78998, by decide⟩ ⟨78999, by decide⟩ ⟨79000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146847) = [(78998, 2), (78999, 2), (79000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum581 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum582 ∈ Elkies28.K28C394.rawData := by simp [Elkies28.K28C394.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum583 ∈ Elkies28.K28C395.rawData := by simp [Elkies28.K28C395.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z031.datum581 (mem394 Elkies28.K28Z031.datum581 hm0) ⟨78998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum582 (mem394 Elkies28.K28Z031.datum582 hm1) ⟨78999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z031.datum583 (mem395 Elkies28.K28Z031.datum583 hm2) ⟨79000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146847

def part000 : List (Fin 149155) := [rowFin 146748, rowFin 146749, rowFin 146750, rowFin 146751, rowFin 146752, rowFin 146753, rowFin 146754, rowFin 146755, rowFin 146756, rowFin 146757]

def part001 : List (Fin 149155) := [rowFin 146758, rowFin 146759, rowFin 146760, rowFin 146761, rowFin 146762, rowFin 146763, rowFin 146764, rowFin 146765, rowFin 146766, rowFin 146767]

def part002 : List (Fin 149155) := [rowFin 146768, rowFin 146769, rowFin 146770, rowFin 146771, rowFin 146772, rowFin 146773, rowFin 146774, rowFin 146775, rowFin 146776, rowFin 146777]

def part003 : List (Fin 149155) := [rowFin 146778, rowFin 146779, rowFin 146780, rowFin 146781, rowFin 146782, rowFin 146783, rowFin 146784, rowFin 146785, rowFin 146786, rowFin 146787]

def part004 : List (Fin 149155) := [rowFin 146788, rowFin 146789, rowFin 146790, rowFin 146791, rowFin 146792, rowFin 146793, rowFin 146794, rowFin 146795, rowFin 146796, rowFin 146797]

def part005 : List (Fin 149155) := [rowFin 146798, rowFin 146799, rowFin 146800, rowFin 146801, rowFin 146802, rowFin 146803, rowFin 146804, rowFin 146805, rowFin 146806, rowFin 146807]

def part006 : List (Fin 149155) := [rowFin 146808, rowFin 146809, rowFin 146810, rowFin 146811, rowFin 146812, rowFin 146813, rowFin 146814, rowFin 146815, rowFin 146816, rowFin 146817]

def part007 : List (Fin 149155) := [rowFin 146818, rowFin 146819, rowFin 146820, rowFin 146821, rowFin 146822, rowFin 146823, rowFin 146824, rowFin 146825, rowFin 146826, rowFin 146827]

def part008 : List (Fin 149155) := [rowFin 146828, rowFin 146829, rowFin 146830, rowFin 146831, rowFin 146832, rowFin 146833, rowFin 146834, rowFin 146835, rowFin 146836, rowFin 146837]

def part009 : List (Fin 149155) := [rowFin 146838, rowFin 146839, rowFin 146840, rowFin 146841, rowFin 146842, rowFin 146843, rowFin 146844, rowFin 146845, rowFin 146846, rowFin 146847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146748.done (And.intro Row146749.done (And.intro Row146750.done (And.intro Row146751.done (And.intro Row146752.done (And.intro Row146753.done (And.intro Row146754.done (And.intro Row146755.done (And.intro Row146756.done (Row146757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146758.done (And.intro Row146759.done (And.intro Row146760.done (And.intro Row146761.done (And.intro Row146762.done (And.intro Row146763.done (And.intro Row146764.done (And.intro Row146765.done (And.intro Row146766.done (Row146767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146768.done (And.intro Row146769.done (And.intro Row146770.done (And.intro Row146771.done (And.intro Row146772.done (And.intro Row146773.done (And.intro Row146774.done (And.intro Row146775.done (And.intro Row146776.done (Row146777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146778.done (And.intro Row146779.done (And.intro Row146780.done (And.intro Row146781.done (And.intro Row146782.done (And.intro Row146783.done (And.intro Row146784.done (And.intro Row146785.done (And.intro Row146786.done (Row146787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146788.done (And.intro Row146789.done (And.intro Row146790.done (And.intro Row146791.done (And.intro Row146792.done (And.intro Row146793.done (And.intro Row146794.done (And.intro Row146795.done (And.intro Row146796.done (Row146797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146798.done (And.intro Row146799.done (And.intro Row146800.done (And.intro Row146801.done (And.intro Row146802.done (And.intro Row146803.done (And.intro Row146804.done (And.intro Row146805.done (And.intro Row146806.done (Row146807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146808.done (And.intro Row146809.done (And.intro Row146810.done (And.intro Row146811.done (And.intro Row146812.done (And.intro Row146813.done (And.intro Row146814.done (And.intro Row146815.done (And.intro Row146816.done (Row146817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146818.done (And.intro Row146819.done (And.intro Row146820.done (And.intro Row146821.done (And.intro Row146822.done (And.intro Row146823.done (And.intro Row146824.done (And.intro Row146825.done (And.intro Row146826.done (Row146827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146828.done (And.intro Row146829.done (And.intro Row146830.done (And.intro Row146831.done (And.intro Row146832.done (And.intro Row146833.done (And.intro Row146834.done (And.intro Row146835.done (And.intro Row146836.done (Row146837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146838.done (And.intro Row146839.done (And.intro Row146840.done (And.intro Row146841.done (And.intro Row146842.done (And.intro Row146843.done (And.intro Row146844.done (And.intro Row146845.done (And.intro Row146846.done (Row146847.done)))))))))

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
end Elkies28.ScalarShards.G132
