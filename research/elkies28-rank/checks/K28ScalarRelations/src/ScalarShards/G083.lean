import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z001
import roots.K28Z002

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G083
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem245 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C245.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem246 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C246.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem247 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C247.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

private lemma mem248 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C248.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N031.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))

namespace Row141848
local instance : Fact (Nat.Prime 600973) := ⟨Elkies28.K28Z001.datum687.prime⟩
noncomputable def split : SplitData 600973 where
  t0 := Elkies28.K28Z001.datum687.translatedRoot
  t1 := Elkies28.K28Z001.datum688.translatedRoot
  t2 := Elkies28.K28Z001.datum689.translatedRoot
  exponent := Elkies28.K28Z001.datum687.exponent
  root0 := Elkies28.K28Z001.datum687.root
  root1 := Elkies28.K28Z001.datum688.root
  root2 := Elkies28.K28Z001.datum689.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49104, by decide⟩ ⟨49105, by decide⟩ ⟨49106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141848) = [(49104, 2), (49105, 2), (49106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum687 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum688 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum689 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum687 (mem245 Elkies28.K28Z001.datum687 hm0) ⟨49104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum688 (mem245 Elkies28.K28Z001.datum688 hm1) ⟨49105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum689 (mem245 Elkies28.K28Z001.datum689 hm2) ⟨49106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141848

namespace Row141849
local instance : Fact (Nat.Prime 601219) := ⟨Elkies28.K28Z001.datum700.prime⟩
noncomputable def split : SplitData 601219 where
  t0 := Elkies28.K28Z001.datum700.translatedRoot
  t1 := Elkies28.K28Z001.datum701.translatedRoot
  t2 := Elkies28.K28Z001.datum702.translatedRoot
  exponent := Elkies28.K28Z001.datum700.exponent
  root0 := Elkies28.K28Z001.datum700.root
  root1 := Elkies28.K28Z001.datum701.root
  root2 := Elkies28.K28Z001.datum702.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49117, by decide⟩ ⟨49118, by decide⟩ ⟨49119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141849) = [(49117, 2), (49118, 2), (49119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum700 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum701 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum702 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum700 (mem245 Elkies28.K28Z001.datum700 hm0) ⟨49117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum701 (mem245 Elkies28.K28Z001.datum701 hm1) ⟨49118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum702 (mem245 Elkies28.K28Z001.datum702 hm2) ⟨49119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141849

namespace Row141850
local instance : Fact (Nat.Prime 601357) := ⟨Elkies28.K28Z001.datum709.prime⟩
noncomputable def split : SplitData 601357 where
  t0 := Elkies28.K28Z001.datum709.translatedRoot
  t1 := Elkies28.K28Z001.datum710.translatedRoot
  t2 := Elkies28.K28Z001.datum711.translatedRoot
  exponent := Elkies28.K28Z001.datum709.exponent
  root0 := Elkies28.K28Z001.datum709.root
  root1 := Elkies28.K28Z001.datum710.root
  root2 := Elkies28.K28Z001.datum711.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49126, by decide⟩ ⟨49127, by decide⟩ ⟨49128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141850) = [(49126, 2), (49127, 2), (49128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum709 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum710 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum711 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum709 (mem245 Elkies28.K28Z001.datum709 hm0) ⟨49126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum710 (mem245 Elkies28.K28Z001.datum710 hm1) ⟨49127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum711 (mem245 Elkies28.K28Z001.datum711 hm2) ⟨49128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141850

namespace Row141851
local instance : Fact (Nat.Prime 601451) := ⟨Elkies28.K28Z001.datum714.prime⟩
noncomputable def split : SplitData 601451 where
  t0 := Elkies28.K28Z001.datum714.translatedRoot
  t1 := Elkies28.K28Z001.datum715.translatedRoot
  t2 := Elkies28.K28Z001.datum716.translatedRoot
  exponent := Elkies28.K28Z001.datum714.exponent
  root0 := Elkies28.K28Z001.datum714.root
  root1 := Elkies28.K28Z001.datum715.root
  root2 := Elkies28.K28Z001.datum716.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49131, by decide⟩ ⟨49132, by decide⟩ ⟨49133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141851) = [(49131, 2), (49132, 2), (49133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum714 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum715 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum716 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum714 (mem245 Elkies28.K28Z001.datum714 hm0) ⟨49131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum715 (mem245 Elkies28.K28Z001.datum715 hm1) ⟨49132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum716 (mem245 Elkies28.K28Z001.datum716 hm2) ⟨49133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141851

namespace Row141852
local instance : Fact (Nat.Prime 601669) := ⟨Elkies28.K28Z001.datum722.prime⟩
noncomputable def split : SplitData 601669 where
  t0 := Elkies28.K28Z001.datum722.translatedRoot
  t1 := Elkies28.K28Z001.datum723.translatedRoot
  t2 := Elkies28.K28Z001.datum724.translatedRoot
  exponent := Elkies28.K28Z001.datum722.exponent
  root0 := Elkies28.K28Z001.datum722.root
  root1 := Elkies28.K28Z001.datum723.root
  root2 := Elkies28.K28Z001.datum724.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49139, by decide⟩ ⟨49140, by decide⟩ ⟨49141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141852) = [(49139, 2), (49140, 2), (49141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum722 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum723 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum724 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum722 (mem245 Elkies28.K28Z001.datum722 hm0) ⟨49139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum723 (mem245 Elkies28.K28Z001.datum723 hm1) ⟨49140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum724 (mem245 Elkies28.K28Z001.datum724 hm2) ⟨49141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141852

namespace Row141853
local instance : Fact (Nat.Prime 601771) := ⟨Elkies28.K28Z001.datum731.prime⟩
noncomputable def split : SplitData 601771 where
  t0 := Elkies28.K28Z001.datum731.translatedRoot
  t1 := Elkies28.K28Z001.datum732.translatedRoot
  t2 := Elkies28.K28Z001.datum733.translatedRoot
  exponent := Elkies28.K28Z001.datum731.exponent
  root0 := Elkies28.K28Z001.datum731.root
  root1 := Elkies28.K28Z001.datum732.root
  root2 := Elkies28.K28Z001.datum733.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49148, by decide⟩ ⟨49149, by decide⟩ ⟨49150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141853) = [(49148, 2), (49149, 2), (49150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum731 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum732 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum733 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum731 (mem245 Elkies28.K28Z001.datum731 hm0) ⟨49148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum732 (mem245 Elkies28.K28Z001.datum732 hm1) ⟨49149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum733 (mem245 Elkies28.K28Z001.datum733 hm2) ⟨49150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141853

namespace Row141854
local instance : Fact (Nat.Prime 601883) := ⟨Elkies28.K28Z001.datum736.prime⟩
noncomputable def split : SplitData 601883 where
  t0 := Elkies28.K28Z001.datum736.translatedRoot
  t1 := Elkies28.K28Z001.datum737.translatedRoot
  t2 := Elkies28.K28Z001.datum738.translatedRoot
  exponent := Elkies28.K28Z001.datum736.exponent
  root0 := Elkies28.K28Z001.datum736.root
  root1 := Elkies28.K28Z001.datum737.root
  root2 := Elkies28.K28Z001.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49153, by decide⟩ ⟨49154, by decide⟩ ⟨49155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141854) = [(49153, 2), (49154, 2), (49155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum736 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum737 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum738 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum736 (mem245 Elkies28.K28Z001.datum736 hm0) ⟨49153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum737 (mem245 Elkies28.K28Z001.datum737 hm1) ⟨49154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum738 (mem245 Elkies28.K28Z001.datum738 hm2) ⟨49155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141854

namespace Row141855
local instance : Fact (Nat.Prime 602033) := ⟨Elkies28.K28Z001.datum746.prime⟩
noncomputable def split : SplitData 602033 where
  t0 := Elkies28.K28Z001.datum746.translatedRoot
  t1 := Elkies28.K28Z001.datum747.translatedRoot
  t2 := Elkies28.K28Z001.datum748.translatedRoot
  exponent := Elkies28.K28Z001.datum746.exponent
  root0 := Elkies28.K28Z001.datum746.root
  root1 := Elkies28.K28Z001.datum747.root
  root2 := Elkies28.K28Z001.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49163, by decide⟩ ⟨49164, by decide⟩ ⟨49165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141855) = [(49163, 2), (49164, 2), (49165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum746 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum747 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum748 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum746 (mem245 Elkies28.K28Z001.datum746 hm0) ⟨49163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum747 (mem245 Elkies28.K28Z001.datum747 hm1) ⟨49164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum748 (mem245 Elkies28.K28Z001.datum748 hm2) ⟨49165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141855

namespace Row141856
local instance : Fact (Nat.Prime 602039) := ⟨Elkies28.K28Z001.datum749.prime⟩
noncomputable def split : SplitData 602039 where
  t0 := Elkies28.K28Z001.datum749.translatedRoot
  t1 := Elkies28.K28Z001.datum750.translatedRoot
  t2 := Elkies28.K28Z001.datum751.translatedRoot
  exponent := Elkies28.K28Z001.datum749.exponent
  root0 := Elkies28.K28Z001.datum749.root
  root1 := Elkies28.K28Z001.datum750.root
  root2 := Elkies28.K28Z001.datum751.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49166, by decide⟩ ⟨49167, by decide⟩ ⟨49168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141856) = [(49166, 2), (49167, 2), (49168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum749 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum750 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum751 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum749 (mem245 Elkies28.K28Z001.datum749 hm0) ⟨49166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum750 (mem245 Elkies28.K28Z001.datum750 hm1) ⟨49167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum751 (mem245 Elkies28.K28Z001.datum751 hm2) ⟨49168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141856

namespace Row141857
local instance : Fact (Nat.Prime 602093) := ⟨Elkies28.K28Z001.datum755.prime⟩
noncomputable def split : SplitData 602093 where
  t0 := Elkies28.K28Z001.datum755.translatedRoot
  t1 := Elkies28.K28Z001.datum756.translatedRoot
  t2 := Elkies28.K28Z001.datum757.translatedRoot
  exponent := Elkies28.K28Z001.datum755.exponent
  root0 := Elkies28.K28Z001.datum755.root
  root1 := Elkies28.K28Z001.datum756.root
  root2 := Elkies28.K28Z001.datum757.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49172, by decide⟩ ⟨49173, by decide⟩ ⟨49174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141857) = [(49172, 2), (49173, 2), (49174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum755 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum756 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum757 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum755 (mem245 Elkies28.K28Z001.datum755 hm0) ⟨49172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum756 (mem245 Elkies28.K28Z001.datum756 hm1) ⟨49173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum757 (mem245 Elkies28.K28Z001.datum757 hm2) ⟨49174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141857

namespace Row141858
local instance : Fact (Nat.Prime 602137) := ⟨Elkies28.K28Z001.datum760.prime⟩
noncomputable def split : SplitData 602137 where
  t0 := Elkies28.K28Z001.datum760.translatedRoot
  t1 := Elkies28.K28Z001.datum761.translatedRoot
  t2 := Elkies28.K28Z001.datum762.translatedRoot
  exponent := Elkies28.K28Z001.datum760.exponent
  root0 := Elkies28.K28Z001.datum760.root
  root1 := Elkies28.K28Z001.datum761.root
  root2 := Elkies28.K28Z001.datum762.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49177, by decide⟩ ⟨49178, by decide⟩ ⟨49179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141858) = [(49177, 2), (49178, 2), (49179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum760 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum761 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum762 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum760 (mem245 Elkies28.K28Z001.datum760 hm0) ⟨49177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum761 (mem245 Elkies28.K28Z001.datum761 hm1) ⟨49178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum762 (mem245 Elkies28.K28Z001.datum762 hm2) ⟨49179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141858

namespace Row141859
local instance : Fact (Nat.Prime 602141) := ⟨Elkies28.K28Z001.datum763.prime⟩
noncomputable def split : SplitData 602141 where
  t0 := Elkies28.K28Z001.datum763.translatedRoot
  t1 := Elkies28.K28Z001.datum764.translatedRoot
  t2 := Elkies28.K28Z001.datum765.translatedRoot
  exponent := Elkies28.K28Z001.datum763.exponent
  root0 := Elkies28.K28Z001.datum763.root
  root1 := Elkies28.K28Z001.datum764.root
  root2 := Elkies28.K28Z001.datum765.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49180, by decide⟩ ⟨49181, by decide⟩ ⟨49182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141859) = [(49180, 2), (49181, 2), (49182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum763 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum764 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum765 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum763 (mem245 Elkies28.K28Z001.datum763 hm0) ⟨49180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum764 (mem245 Elkies28.K28Z001.datum764 hm1) ⟨49181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum765 (mem245 Elkies28.K28Z001.datum765 hm2) ⟨49182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141859

namespace Row141860
local instance : Fact (Nat.Prime 602197) := ⟨Elkies28.K28Z001.datum766.prime⟩
noncomputable def split : SplitData 602197 where
  t0 := Elkies28.K28Z001.datum766.translatedRoot
  t1 := Elkies28.K28Z001.datum767.translatedRoot
  t2 := Elkies28.K28Z001.datum768.translatedRoot
  exponent := Elkies28.K28Z001.datum766.exponent
  root0 := Elkies28.K28Z001.datum766.root
  root1 := Elkies28.K28Z001.datum767.root
  root2 := Elkies28.K28Z001.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49183, by decide⟩ ⟨49184, by decide⟩ ⟨49185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141860) = [(49183, 2), (49184, 2), (49185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum766 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum767 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum768 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum766 (mem245 Elkies28.K28Z001.datum766 hm0) ⟨49183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum767 (mem245 Elkies28.K28Z001.datum767 hm1) ⟨49184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum768 (mem245 Elkies28.K28Z001.datum768 hm2) ⟨49185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141860

namespace Row141861
local instance : Fact (Nat.Prime 602221) := ⟨Elkies28.K28Z001.datum769.prime⟩
noncomputable def split : SplitData 602221 where
  t0 := Elkies28.K28Z001.datum769.translatedRoot
  t1 := Elkies28.K28Z001.datum770.translatedRoot
  t2 := Elkies28.K28Z001.datum771.translatedRoot
  exponent := Elkies28.K28Z001.datum769.exponent
  root0 := Elkies28.K28Z001.datum769.root
  root1 := Elkies28.K28Z001.datum770.root
  root2 := Elkies28.K28Z001.datum771.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49186, by decide⟩ ⟨49187, by decide⟩ ⟨49188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141861) = [(49186, 2), (49187, 2), (49188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum769 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum770 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum771 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum769 (mem245 Elkies28.K28Z001.datum769 hm0) ⟨49186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum770 (mem245 Elkies28.K28Z001.datum770 hm1) ⟨49187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum771 (mem245 Elkies28.K28Z001.datum771 hm2) ⟨49188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141861

namespace Row141862
local instance : Fact (Nat.Prime 602521) := ⟨Elkies28.K28Z001.datum790.prime⟩
noncomputable def split : SplitData 602521 where
  t0 := Elkies28.K28Z001.datum790.translatedRoot
  t1 := Elkies28.K28Z001.datum791.translatedRoot
  t2 := Elkies28.K28Z001.datum792.translatedRoot
  exponent := Elkies28.K28Z001.datum790.exponent
  root0 := Elkies28.K28Z001.datum790.root
  root1 := Elkies28.K28Z001.datum791.root
  root2 := Elkies28.K28Z001.datum792.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49207, by decide⟩ ⟨49208, by decide⟩ ⟨49209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141862) = [(49207, 2), (49208, 2), (49209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum790 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum791 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum792 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum790 (mem246 Elkies28.K28Z001.datum790 hm0) ⟨49207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum791 (mem246 Elkies28.K28Z001.datum791 hm1) ⟨49208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum792 (mem246 Elkies28.K28Z001.datum792 hm2) ⟨49209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141862

namespace Row141863
local instance : Fact (Nat.Prime 602543) := ⟨Elkies28.K28Z001.datum793.prime⟩
noncomputable def split : SplitData 602543 where
  t0 := Elkies28.K28Z001.datum793.translatedRoot
  t1 := Elkies28.K28Z001.datum794.translatedRoot
  t2 := Elkies28.K28Z001.datum795.translatedRoot
  exponent := Elkies28.K28Z001.datum793.exponent
  root0 := Elkies28.K28Z001.datum793.root
  root1 := Elkies28.K28Z001.datum794.root
  root2 := Elkies28.K28Z001.datum795.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49210, by decide⟩ ⟨49211, by decide⟩ ⟨49212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141863) = [(49210, 2), (49211, 2), (49212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum793 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum794 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum795 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum793 (mem246 Elkies28.K28Z001.datum793 hm0) ⟨49210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum794 (mem246 Elkies28.K28Z001.datum794 hm1) ⟨49211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum795 (mem246 Elkies28.K28Z001.datum795 hm2) ⟨49212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141863

namespace Row141864
local instance : Fact (Nat.Prime 602551) := ⟨Elkies28.K28Z001.datum796.prime⟩
noncomputable def split : SplitData 602551 where
  t0 := Elkies28.K28Z001.datum796.translatedRoot
  t1 := Elkies28.K28Z001.datum797.translatedRoot
  t2 := Elkies28.K28Z001.datum798.translatedRoot
  exponent := Elkies28.K28Z001.datum796.exponent
  root0 := Elkies28.K28Z001.datum796.root
  root1 := Elkies28.K28Z001.datum797.root
  root2 := Elkies28.K28Z001.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49213, by decide⟩ ⟨49214, by decide⟩ ⟨49215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141864) = [(49213, 2), (49214, 2), (49215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum796 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum797 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum798 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum796 (mem246 Elkies28.K28Z001.datum796 hm0) ⟨49213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum797 (mem246 Elkies28.K28Z001.datum797 hm1) ⟨49214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum798 (mem246 Elkies28.K28Z001.datum798 hm2) ⟨49215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141864

namespace Row141865
local instance : Fact (Nat.Prime 602639) := ⟨Elkies28.K28Z001.datum801.prime⟩
noncomputable def split : SplitData 602639 where
  t0 := Elkies28.K28Z001.datum801.translatedRoot
  t1 := Elkies28.K28Z001.datum802.translatedRoot
  t2 := Elkies28.K28Z001.datum803.translatedRoot
  exponent := Elkies28.K28Z001.datum801.exponent
  root0 := Elkies28.K28Z001.datum801.root
  root1 := Elkies28.K28Z001.datum802.root
  root2 := Elkies28.K28Z001.datum803.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49218, by decide⟩ ⟨49219, by decide⟩ ⟨49220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141865) = [(49218, 2), (49219, 2), (49220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum801 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum802 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum803 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum801 (mem246 Elkies28.K28Z001.datum801 hm0) ⟨49218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum802 (mem246 Elkies28.K28Z001.datum802 hm1) ⟨49219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum803 (mem246 Elkies28.K28Z001.datum803 hm2) ⟨49220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141865

namespace Row141866
local instance : Fact (Nat.Prime 602677) := ⟨Elkies28.K28Z001.datum804.prime⟩
noncomputable def split : SplitData 602677 where
  t0 := Elkies28.K28Z001.datum804.translatedRoot
  t1 := Elkies28.K28Z001.datum805.translatedRoot
  t2 := Elkies28.K28Z001.datum806.translatedRoot
  exponent := Elkies28.K28Z001.datum804.exponent
  root0 := Elkies28.K28Z001.datum804.root
  root1 := Elkies28.K28Z001.datum805.root
  root2 := Elkies28.K28Z001.datum806.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49221, by decide⟩ ⟨49222, by decide⟩ ⟨49223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141866) = [(49221, 2), (49222, 2), (49223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum804 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum805 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum806 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum804 (mem246 Elkies28.K28Z001.datum804 hm0) ⟨49221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum805 (mem246 Elkies28.K28Z001.datum805 hm1) ⟨49222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum806 (mem246 Elkies28.K28Z001.datum806 hm2) ⟨49223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141866

namespace Row141867
local instance : Fact (Nat.Prime 602743) := ⟨Elkies28.K28Z001.datum813.prime⟩
noncomputable def split : SplitData 602743 where
  t0 := Elkies28.K28Z001.datum813.translatedRoot
  t1 := Elkies28.K28Z001.datum814.translatedRoot
  t2 := Elkies28.K28Z001.datum815.translatedRoot
  exponent := Elkies28.K28Z001.datum813.exponent
  root0 := Elkies28.K28Z001.datum813.root
  root1 := Elkies28.K28Z001.datum814.root
  root2 := Elkies28.K28Z001.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49230, by decide⟩ ⟨49231, by decide⟩ ⟨49232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141867) = [(49230, 2), (49231, 2), (49232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum813 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum814 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum815 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum813 (mem246 Elkies28.K28Z001.datum813 hm0) ⟨49230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum814 (mem246 Elkies28.K28Z001.datum814 hm1) ⟨49231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum815 (mem246 Elkies28.K28Z001.datum815 hm2) ⟨49232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141867

namespace Row141868
local instance : Fact (Nat.Prime 603077) := ⟨Elkies28.K28Z001.datum831.prime⟩
noncomputable def split : SplitData 603077 where
  t0 := Elkies28.K28Z001.datum831.translatedRoot
  t1 := Elkies28.K28Z001.datum832.translatedRoot
  t2 := Elkies28.K28Z001.datum833.translatedRoot
  exponent := Elkies28.K28Z001.datum831.exponent
  root0 := Elkies28.K28Z001.datum831.root
  root1 := Elkies28.K28Z001.datum832.root
  root2 := Elkies28.K28Z001.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49248, by decide⟩ ⟨49249, by decide⟩ ⟨49250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141868) = [(49248, 2), (49249, 2), (49250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum831 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum832 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum833 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum831 (mem246 Elkies28.K28Z001.datum831 hm0) ⟨49248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum832 (mem246 Elkies28.K28Z001.datum832 hm1) ⟨49249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum833 (mem246 Elkies28.K28Z001.datum833 hm2) ⟨49250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141868

namespace Row141869
local instance : Fact (Nat.Prime 603101) := ⟨Elkies28.K28Z001.datum834.prime⟩
noncomputable def split : SplitData 603101 where
  t0 := Elkies28.K28Z001.datum834.translatedRoot
  t1 := Elkies28.K28Z001.datum835.translatedRoot
  t2 := Elkies28.K28Z001.datum836.translatedRoot
  exponent := Elkies28.K28Z001.datum834.exponent
  root0 := Elkies28.K28Z001.datum834.root
  root1 := Elkies28.K28Z001.datum835.root
  root2 := Elkies28.K28Z001.datum836.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49251, by decide⟩ ⟨49252, by decide⟩ ⟨49253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141869) = [(49251, 2), (49252, 2), (49253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum834 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum835 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum836 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum834 (mem246 Elkies28.K28Z001.datum834 hm0) ⟨49251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum835 (mem246 Elkies28.K28Z001.datum835 hm1) ⟨49252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum836 (mem246 Elkies28.K28Z001.datum836 hm2) ⟨49253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141869

namespace Row141870
local instance : Fact (Nat.Prime 603209) := ⟨Elkies28.K28Z001.datum843.prime⟩
noncomputable def split : SplitData 603209 where
  t0 := Elkies28.K28Z001.datum843.translatedRoot
  t1 := Elkies28.K28Z001.datum844.translatedRoot
  t2 := Elkies28.K28Z001.datum845.translatedRoot
  exponent := Elkies28.K28Z001.datum843.exponent
  root0 := Elkies28.K28Z001.datum843.root
  root1 := Elkies28.K28Z001.datum844.root
  root2 := Elkies28.K28Z001.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49260, by decide⟩ ⟨49261, by decide⟩ ⟨49262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141870) = [(49260, 2), (49261, 2), (49262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum843 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum844 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum845 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum843 (mem246 Elkies28.K28Z001.datum843 hm0) ⟨49260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum844 (mem246 Elkies28.K28Z001.datum844 hm1) ⟨49261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum845 (mem246 Elkies28.K28Z001.datum845 hm2) ⟨49262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141870

namespace Row141871
local instance : Fact (Nat.Prime 603227) := ⟨Elkies28.K28Z001.datum847.prime⟩
noncomputable def split : SplitData 603227 where
  t0 := Elkies28.K28Z001.datum847.translatedRoot
  t1 := Elkies28.K28Z001.datum848.translatedRoot
  t2 := Elkies28.K28Z001.datum849.translatedRoot
  exponent := Elkies28.K28Z001.datum847.exponent
  root0 := Elkies28.K28Z001.datum847.root
  root1 := Elkies28.K28Z001.datum848.root
  root2 := Elkies28.K28Z001.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49264, by decide⟩ ⟨49265, by decide⟩ ⟨49266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141871) = [(49264, 2), (49265, 2), (49266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum847 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum848 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum849 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum847 (mem246 Elkies28.K28Z001.datum847 hm0) ⟨49264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum848 (mem246 Elkies28.K28Z001.datum848 hm1) ⟨49265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum849 (mem246 Elkies28.K28Z001.datum849 hm2) ⟨49266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141871

namespace Row141872
local instance : Fact (Nat.Prime 603389) := ⟨Elkies28.K28Z001.datum854.prime⟩
noncomputable def split : SplitData 603389 where
  t0 := Elkies28.K28Z001.datum854.translatedRoot
  t1 := Elkies28.K28Z001.datum855.translatedRoot
  t2 := Elkies28.K28Z001.datum856.translatedRoot
  exponent := Elkies28.K28Z001.datum854.exponent
  root0 := Elkies28.K28Z001.datum854.root
  root1 := Elkies28.K28Z001.datum855.root
  root2 := Elkies28.K28Z001.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49271, by decide⟩ ⟨49272, by decide⟩ ⟨49273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141872) = [(49271, 2), (49272, 2), (49273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum854 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum855 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum856 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum854 (mem246 Elkies28.K28Z001.datum854 hm0) ⟨49271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum855 (mem246 Elkies28.K28Z001.datum855 hm1) ⟨49272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum856 (mem246 Elkies28.K28Z001.datum856 hm2) ⟨49273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141872

namespace Row141873
local instance : Fact (Nat.Prime 603401) := ⟨Elkies28.K28Z001.datum857.prime⟩
noncomputable def split : SplitData 603401 where
  t0 := Elkies28.K28Z001.datum857.translatedRoot
  t1 := Elkies28.K28Z001.datum858.translatedRoot
  t2 := Elkies28.K28Z001.datum859.translatedRoot
  exponent := Elkies28.K28Z001.datum857.exponent
  root0 := Elkies28.K28Z001.datum857.root
  root1 := Elkies28.K28Z001.datum858.root
  root2 := Elkies28.K28Z001.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49274, by decide⟩ ⟨49275, by decide⟩ ⟨49276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141873) = [(49274, 2), (49275, 2), (49276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum857 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum858 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum859 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum857 (mem246 Elkies28.K28Z001.datum857 hm0) ⟨49274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum858 (mem246 Elkies28.K28Z001.datum858 hm1) ⟨49275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum859 (mem246 Elkies28.K28Z001.datum859 hm2) ⟨49276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141873

namespace Row141874
local instance : Fact (Nat.Prime 603503) := ⟨Elkies28.K28Z001.datum863.prime⟩
noncomputable def split : SplitData 603503 where
  t0 := Elkies28.K28Z001.datum863.translatedRoot
  t1 := Elkies28.K28Z001.datum864.translatedRoot
  t2 := Elkies28.K28Z001.datum865.translatedRoot
  exponent := Elkies28.K28Z001.datum863.exponent
  root0 := Elkies28.K28Z001.datum863.root
  root1 := Elkies28.K28Z001.datum864.root
  root2 := Elkies28.K28Z001.datum865.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49280, by decide⟩ ⟨49281, by decide⟩ ⟨49282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141874) = [(49280, 2), (49281, 2), (49282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum863 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum864 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum865 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum863 (mem246 Elkies28.K28Z001.datum863 hm0) ⟨49280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum864 (mem246 Elkies28.K28Z001.datum864 hm1) ⟨49281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum865 (mem246 Elkies28.K28Z001.datum865 hm2) ⟨49282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141874

namespace Row141875
local instance : Fact (Nat.Prime 603521) := ⟨Elkies28.K28Z001.datum866.prime⟩
noncomputable def split : SplitData 603521 where
  t0 := Elkies28.K28Z001.datum866.translatedRoot
  t1 := Elkies28.K28Z001.datum867.translatedRoot
  t2 := Elkies28.K28Z001.datum868.translatedRoot
  exponent := Elkies28.K28Z001.datum866.exponent
  root0 := Elkies28.K28Z001.datum866.root
  root1 := Elkies28.K28Z001.datum867.root
  root2 := Elkies28.K28Z001.datum868.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49283, by decide⟩ ⟨49284, by decide⟩ ⟨49285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141875) = [(49283, 2), (49284, 2), (49285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum866 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum867 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum868 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum866 (mem246 Elkies28.K28Z001.datum866 hm0) ⟨49283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum867 (mem246 Elkies28.K28Z001.datum867 hm1) ⟨49284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum868 (mem246 Elkies28.K28Z001.datum868 hm2) ⟨49285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141875

namespace Row141876
local instance : Fact (Nat.Prime 603529) := ⟨Elkies28.K28Z001.datum870.prime⟩
noncomputable def split : SplitData 603529 where
  t0 := Elkies28.K28Z001.datum870.translatedRoot
  t1 := Elkies28.K28Z001.datum871.translatedRoot
  t2 := Elkies28.K28Z001.datum872.translatedRoot
  exponent := Elkies28.K28Z001.datum870.exponent
  root0 := Elkies28.K28Z001.datum870.root
  root1 := Elkies28.K28Z001.datum871.root
  root2 := Elkies28.K28Z001.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49287, by decide⟩ ⟨49288, by decide⟩ ⟨49289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141876) = [(49287, 2), (49288, 2), (49289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum870 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum871 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum872 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum870 (mem246 Elkies28.K28Z001.datum870 hm0) ⟨49287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum871 (mem246 Elkies28.K28Z001.datum871 hm1) ⟨49288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum872 (mem246 Elkies28.K28Z001.datum872 hm2) ⟨49289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141876

namespace Row141877
local instance : Fact (Nat.Prime 603557) := ⟨Elkies28.K28Z001.datum875.prime⟩
noncomputable def split : SplitData 603557 where
  t0 := Elkies28.K28Z001.datum875.translatedRoot
  t1 := Elkies28.K28Z001.datum876.translatedRoot
  t2 := Elkies28.K28Z001.datum877.translatedRoot
  exponent := Elkies28.K28Z001.datum875.exponent
  root0 := Elkies28.K28Z001.datum875.root
  root1 := Elkies28.K28Z001.datum876.root
  root2 := Elkies28.K28Z001.datum877.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49292, by decide⟩ ⟨49293, by decide⟩ ⟨49294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141877) = [(49292, 2), (49293, 2), (49294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum875 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum876 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum877 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum875 (mem246 Elkies28.K28Z001.datum875 hm0) ⟨49292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum876 (mem246 Elkies28.K28Z001.datum876 hm1) ⟨49293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum877 (mem246 Elkies28.K28Z001.datum877 hm2) ⟨49294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141877

namespace Row141878
local instance : Fact (Nat.Prime 603623) := ⟨Elkies28.K28Z001.datum879.prime⟩
noncomputable def split : SplitData 603623 where
  t0 := Elkies28.K28Z001.datum879.translatedRoot
  t1 := Elkies28.K28Z001.datum880.translatedRoot
  t2 := Elkies28.K28Z001.datum881.translatedRoot
  exponent := Elkies28.K28Z001.datum879.exponent
  root0 := Elkies28.K28Z001.datum879.root
  root1 := Elkies28.K28Z001.datum880.root
  root2 := Elkies28.K28Z001.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49296, by decide⟩ ⟨49297, by decide⟩ ⟨49298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141878) = [(49296, 2), (49297, 2), (49298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum879 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum880 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum881 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum879 (mem246 Elkies28.K28Z001.datum879 hm0) ⟨49296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum880 (mem246 Elkies28.K28Z001.datum880 hm1) ⟨49297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum881 (mem246 Elkies28.K28Z001.datum881 hm2) ⟨49298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141878

namespace Row141879
local instance : Fact (Nat.Prime 603739) := ⟨Elkies28.K28Z001.datum885.prime⟩
noncomputable def split : SplitData 603739 where
  t0 := Elkies28.K28Z001.datum885.translatedRoot
  t1 := Elkies28.K28Z001.datum886.translatedRoot
  t2 := Elkies28.K28Z001.datum887.translatedRoot
  exponent := Elkies28.K28Z001.datum885.exponent
  root0 := Elkies28.K28Z001.datum885.root
  root1 := Elkies28.K28Z001.datum886.root
  root2 := Elkies28.K28Z001.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49302, by decide⟩ ⟨49303, by decide⟩ ⟨49304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141879) = [(49302, 2), (49303, 2), (49304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum885 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum886 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum887 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum885 (mem246 Elkies28.K28Z001.datum885 hm0) ⟨49302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum886 (mem246 Elkies28.K28Z001.datum886 hm1) ⟨49303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum887 (mem246 Elkies28.K28Z001.datum887 hm2) ⟨49304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141879

namespace Row141880
local instance : Fact (Nat.Prime 603761) := ⟨Elkies28.K28Z001.datum888.prime⟩
noncomputable def split : SplitData 603761 where
  t0 := Elkies28.K28Z001.datum888.translatedRoot
  t1 := Elkies28.K28Z001.datum889.translatedRoot
  t2 := Elkies28.K28Z001.datum890.translatedRoot
  exponent := Elkies28.K28Z001.datum888.exponent
  root0 := Elkies28.K28Z001.datum888.root
  root1 := Elkies28.K28Z001.datum889.root
  root2 := Elkies28.K28Z001.datum890.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49305, by decide⟩ ⟨49306, by decide⟩ ⟨49307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141880) = [(49305, 2), (49306, 2), (49307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum888 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum889 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum890 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum888 (mem246 Elkies28.K28Z001.datum888 hm0) ⟨49305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum889 (mem246 Elkies28.K28Z001.datum889 hm1) ⟨49306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum890 (mem246 Elkies28.K28Z001.datum890 hm2) ⟨49307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141880

namespace Row141881
local instance : Fact (Nat.Prime 603847) := ⟨Elkies28.K28Z001.datum896.prime⟩
noncomputable def split : SplitData 603847 where
  t0 := Elkies28.K28Z001.datum896.translatedRoot
  t1 := Elkies28.K28Z001.datum897.translatedRoot
  t2 := Elkies28.K28Z001.datum898.translatedRoot
  exponent := Elkies28.K28Z001.datum896.exponent
  root0 := Elkies28.K28Z001.datum896.root
  root1 := Elkies28.K28Z001.datum897.root
  root2 := Elkies28.K28Z001.datum898.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49313, by decide⟩ ⟨49314, by decide⟩ ⟨49315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141881) = [(49313, 2), (49314, 2), (49315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum896 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum897 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum898 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum896 (mem246 Elkies28.K28Z001.datum896 hm0) ⟨49313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum897 (mem246 Elkies28.K28Z001.datum897 hm1) ⟨49314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum898 (mem246 Elkies28.K28Z001.datum898 hm2) ⟨49315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141881

namespace Row141882
local instance : Fact (Nat.Prime 603893) := ⟨Elkies28.K28Z001.datum899.prime⟩
noncomputable def split : SplitData 603893 where
  t0 := Elkies28.K28Z001.datum899.translatedRoot
  t1 := Elkies28.K28Z001.datum900.translatedRoot
  t2 := Elkies28.K28Z001.datum901.translatedRoot
  exponent := Elkies28.K28Z001.datum899.exponent
  root0 := Elkies28.K28Z001.datum899.root
  root1 := Elkies28.K28Z001.datum900.root
  root2 := Elkies28.K28Z001.datum901.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49316, by decide⟩ ⟨49317, by decide⟩ ⟨49318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141882) = [(49316, 2), (49317, 2), (49318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum899 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum900 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum901 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum899 (mem246 Elkies28.K28Z001.datum899 hm0) ⟨49316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum900 (mem246 Elkies28.K28Z001.datum900 hm1) ⟨49317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum901 (mem246 Elkies28.K28Z001.datum901 hm2) ⟨49318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141882

namespace Row141883
local instance : Fact (Nat.Prime 603919) := ⟨Elkies28.K28Z001.datum904.prime⟩
noncomputable def split : SplitData 603919 where
  t0 := Elkies28.K28Z001.datum904.translatedRoot
  t1 := Elkies28.K28Z001.datum905.translatedRoot
  t2 := Elkies28.K28Z001.datum906.translatedRoot
  exponent := Elkies28.K28Z001.datum904.exponent
  root0 := Elkies28.K28Z001.datum904.root
  root1 := Elkies28.K28Z001.datum905.root
  root2 := Elkies28.K28Z001.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49321, by decide⟩ ⟨49322, by decide⟩ ⟨49323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141883) = [(49321, 2), (49322, 2), (49323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum904 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum905 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum906 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum904 (mem246 Elkies28.K28Z001.datum904 hm0) ⟨49321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum905 (mem246 Elkies28.K28Z001.datum905 hm1) ⟨49322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum906 (mem246 Elkies28.K28Z001.datum906 hm2) ⟨49323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141883

namespace Row141884
local instance : Fact (Nat.Prime 603989) := ⟨Elkies28.K28Z001.datum910.prime⟩
noncomputable def split : SplitData 603989 where
  t0 := Elkies28.K28Z001.datum910.translatedRoot
  t1 := Elkies28.K28Z001.datum911.translatedRoot
  t2 := Elkies28.K28Z001.datum912.translatedRoot
  exponent := Elkies28.K28Z001.datum910.exponent
  root0 := Elkies28.K28Z001.datum910.root
  root1 := Elkies28.K28Z001.datum911.root
  root2 := Elkies28.K28Z001.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49327, by decide⟩ ⟨49328, by decide⟩ ⟨49329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141884) = [(49327, 2), (49328, 2), (49329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum910 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum911 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum912 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum910 (mem246 Elkies28.K28Z001.datum910 hm0) ⟨49327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum911 (mem246 Elkies28.K28Z001.datum911 hm1) ⟨49328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum912 (mem246 Elkies28.K28Z001.datum912 hm2) ⟨49329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141884

namespace Row141885
local instance : Fact (Nat.Prime 604007) := ⟨Elkies28.K28Z001.datum913.prime⟩
noncomputable def split : SplitData 604007 where
  t0 := Elkies28.K28Z001.datum913.translatedRoot
  t1 := Elkies28.K28Z001.datum914.translatedRoot
  t2 := Elkies28.K28Z001.datum915.translatedRoot
  exponent := Elkies28.K28Z001.datum913.exponent
  root0 := Elkies28.K28Z001.datum913.root
  root1 := Elkies28.K28Z001.datum914.root
  root2 := Elkies28.K28Z001.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49330, by decide⟩ ⟨49331, by decide⟩ ⟨49332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141885) = [(49330, 2), (49331, 2), (49332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum913 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum914 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum915 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum913 (mem246 Elkies28.K28Z001.datum913 hm0) ⟨49330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum914 (mem246 Elkies28.K28Z001.datum914 hm1) ⟨49331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum915 (mem246 Elkies28.K28Z001.datum915 hm2) ⟨49332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141885

namespace Row141886
local instance : Fact (Nat.Prime 604433) := ⟨Elkies28.K28Z001.datum933.prime⟩
noncomputable def split : SplitData 604433 where
  t0 := Elkies28.K28Z001.datum933.translatedRoot
  t1 := Elkies28.K28Z001.datum934.translatedRoot
  t2 := Elkies28.K28Z001.datum935.translatedRoot
  exponent := Elkies28.K28Z001.datum933.exponent
  root0 := Elkies28.K28Z001.datum933.root
  root1 := Elkies28.K28Z001.datum934.root
  root2 := Elkies28.K28Z001.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49350, by decide⟩ ⟨49351, by decide⟩ ⟨49352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141886) = [(49350, 2), (49351, 2), (49352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum933 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum934 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum935 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum933 (mem246 Elkies28.K28Z001.datum933 hm0) ⟨49350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum934 (mem246 Elkies28.K28Z001.datum934 hm1) ⟨49351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum935 (mem246 Elkies28.K28Z001.datum935 hm2) ⟨49352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141886

namespace Row141887
local instance : Fact (Nat.Prime 604589) := ⟨Elkies28.K28Z001.datum941.prime⟩
noncomputable def split : SplitData 604589 where
  t0 := Elkies28.K28Z001.datum941.translatedRoot
  t1 := Elkies28.K28Z001.datum942.translatedRoot
  t2 := Elkies28.K28Z001.datum943.translatedRoot
  exponent := Elkies28.K28Z001.datum941.exponent
  root0 := Elkies28.K28Z001.datum941.root
  root1 := Elkies28.K28Z001.datum942.root
  root2 := Elkies28.K28Z001.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49358, by decide⟩ ⟨49359, by decide⟩ ⟨49360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141887) = [(49358, 2), (49359, 2), (49360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum941 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum942 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum943 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum941 (mem246 Elkies28.K28Z001.datum941 hm0) ⟨49358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum942 (mem246 Elkies28.K28Z001.datum942 hm1) ⟨49359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum943 (mem246 Elkies28.K28Z001.datum943 hm2) ⟨49360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141887

namespace Row141888
local instance : Fact (Nat.Prime 604753) := ⟨Elkies28.K28Z001.datum953.prime⟩
noncomputable def split : SplitData 604753 where
  t0 := Elkies28.K28Z001.datum953.translatedRoot
  t1 := Elkies28.K28Z001.datum954.translatedRoot
  t2 := Elkies28.K28Z001.datum955.translatedRoot
  exponent := Elkies28.K28Z001.datum953.exponent
  root0 := Elkies28.K28Z001.datum953.root
  root1 := Elkies28.K28Z001.datum954.root
  root2 := Elkies28.K28Z001.datum955.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49370, by decide⟩ ⟨49371, by decide⟩ ⟨49372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141888) = [(49370, 2), (49371, 2), (49372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum953 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum954 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum955 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum953 (mem246 Elkies28.K28Z001.datum953 hm0) ⟨49370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum954 (mem246 Elkies28.K28Z001.datum954 hm1) ⟨49371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum955 (mem246 Elkies28.K28Z001.datum955 hm2) ⟨49372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141888

namespace Row141889
local instance : Fact (Nat.Prime 604823) := ⟨Elkies28.K28Z001.datum960.prime⟩
noncomputable def split : SplitData 604823 where
  t0 := Elkies28.K28Z001.datum960.translatedRoot
  t1 := Elkies28.K28Z001.datum961.translatedRoot
  t2 := Elkies28.K28Z001.datum962.translatedRoot
  exponent := Elkies28.K28Z001.datum960.exponent
  root0 := Elkies28.K28Z001.datum960.root
  root1 := Elkies28.K28Z001.datum961.root
  root2 := Elkies28.K28Z001.datum962.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49377, by decide⟩ ⟨49378, by decide⟩ ⟨49379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141889) = [(49377, 2), (49378, 2), (49379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum960 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum961 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum962 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum960 (mem246 Elkies28.K28Z001.datum960 hm0) ⟨49377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum961 (mem246 Elkies28.K28Z001.datum961 hm1) ⟨49378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum962 (mem246 Elkies28.K28Z001.datum962 hm2) ⟨49379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141889

namespace Row141890
local instance : Fact (Nat.Prime 604829) := ⟨Elkies28.K28Z001.datum963.prime⟩
noncomputable def split : SplitData 604829 where
  t0 := Elkies28.K28Z001.datum963.translatedRoot
  t1 := Elkies28.K28Z001.datum964.translatedRoot
  t2 := Elkies28.K28Z001.datum965.translatedRoot
  exponent := Elkies28.K28Z001.datum963.exponent
  root0 := Elkies28.K28Z001.datum963.root
  root1 := Elkies28.K28Z001.datum964.root
  root2 := Elkies28.K28Z001.datum965.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49380, by decide⟩ ⟨49381, by decide⟩ ⟨49382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141890) = [(49380, 2), (49381, 2), (49382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum963 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum964 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum965 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum963 (mem246 Elkies28.K28Z001.datum963 hm0) ⟨49380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum964 (mem246 Elkies28.K28Z001.datum964 hm1) ⟨49381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum965 (mem246 Elkies28.K28Z001.datum965 hm2) ⟨49382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141890

namespace Row141891
local instance : Fact (Nat.Prime 604867) := ⟨Elkies28.K28Z001.datum968.prime⟩
noncomputable def split : SplitData 604867 where
  t0 := Elkies28.K28Z001.datum968.translatedRoot
  t1 := Elkies28.K28Z001.datum969.translatedRoot
  t2 := Elkies28.K28Z001.datum970.translatedRoot
  exponent := Elkies28.K28Z001.datum968.exponent
  root0 := Elkies28.K28Z001.datum968.root
  root1 := Elkies28.K28Z001.datum969.root
  root2 := Elkies28.K28Z001.datum970.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49385, by decide⟩ ⟨49386, by decide⟩ ⟨49387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141891) = [(49385, 2), (49386, 2), (49387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum968 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum969 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum970 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum968 (mem246 Elkies28.K28Z001.datum968 hm0) ⟨49385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum969 (mem246 Elkies28.K28Z001.datum969 hm1) ⟨49386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum970 (mem246 Elkies28.K28Z001.datum970 hm2) ⟨49387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141891

namespace Row141892
local instance : Fact (Nat.Prime 604931) := ⟨Elkies28.K28Z001.datum973.prime⟩
noncomputable def split : SplitData 604931 where
  t0 := Elkies28.K28Z001.datum973.translatedRoot
  t1 := Elkies28.K28Z001.datum974.translatedRoot
  t2 := Elkies28.K28Z001.datum975.translatedRoot
  exponent := Elkies28.K28Z001.datum973.exponent
  root0 := Elkies28.K28Z001.datum973.root
  root1 := Elkies28.K28Z001.datum974.root
  root2 := Elkies28.K28Z001.datum975.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49390, by decide⟩ ⟨49391, by decide⟩ ⟨49392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141892) = [(49390, 2), (49391, 2), (49392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum973 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum974 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum975 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum973 (mem246 Elkies28.K28Z001.datum973 hm0) ⟨49390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum974 (mem246 Elkies28.K28Z001.datum974 hm1) ⟨49391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum975 (mem246 Elkies28.K28Z001.datum975 hm2) ⟨49392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141892

namespace Row141893
local instance : Fact (Nat.Prime 605039) := ⟨Elkies28.K28Z001.datum980.prime⟩
noncomputable def split : SplitData 605039 where
  t0 := Elkies28.K28Z001.datum980.translatedRoot
  t1 := Elkies28.K28Z001.datum981.translatedRoot
  t2 := Elkies28.K28Z001.datum982.translatedRoot
  exponent := Elkies28.K28Z001.datum980.exponent
  root0 := Elkies28.K28Z001.datum980.root
  root1 := Elkies28.K28Z001.datum981.root
  root2 := Elkies28.K28Z001.datum982.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49397, by decide⟩ ⟨49398, by decide⟩ ⟨49399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141893) = [(49397, 2), (49398, 2), (49399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum980 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum981 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum982 ∈ Elkies28.K28C246.rawData := by simp [Elkies28.K28C246.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum980 (mem246 Elkies28.K28Z001.datum980 hm0) ⟨49397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum981 (mem246 Elkies28.K28Z001.datum981 hm1) ⟨49398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum982 (mem246 Elkies28.K28Z001.datum982 hm2) ⟨49399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141893

namespace Row141894
local instance : Fact (Nat.Prime 605113) := ⟨Elkies28.K28Z001.datum984.prime⟩
noncomputable def split : SplitData 605113 where
  t0 := Elkies28.K28Z001.datum984.translatedRoot
  t1 := Elkies28.K28Z001.datum985.translatedRoot
  t2 := Elkies28.K28Z001.datum986.translatedRoot
  exponent := Elkies28.K28Z001.datum984.exponent
  root0 := Elkies28.K28Z001.datum984.root
  root1 := Elkies28.K28Z001.datum985.root
  root2 := Elkies28.K28Z001.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49401, by decide⟩ ⟨49402, by decide⟩ ⟨49403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141894) = [(49401, 2), (49402, 2), (49403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum984 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum985 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum986 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum984 (mem247 Elkies28.K28Z001.datum984 hm0) ⟨49401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum985 (mem247 Elkies28.K28Z001.datum985 hm1) ⟨49402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum986 (mem247 Elkies28.K28Z001.datum986 hm2) ⟨49403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141894

namespace Row141895
local instance : Fact (Nat.Prime 605147) := ⟨Elkies28.K28Z001.datum987.prime⟩
noncomputable def split : SplitData 605147 where
  t0 := Elkies28.K28Z001.datum987.translatedRoot
  t1 := Elkies28.K28Z001.datum988.translatedRoot
  t2 := Elkies28.K28Z001.datum989.translatedRoot
  exponent := Elkies28.K28Z001.datum987.exponent
  root0 := Elkies28.K28Z001.datum987.root
  root1 := Elkies28.K28Z001.datum988.root
  root2 := Elkies28.K28Z001.datum989.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49404, by decide⟩ ⟨49405, by decide⟩ ⟨49406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141895) = [(49404, 2), (49405, 2), (49406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum987 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum988 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum989 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum987 (mem247 Elkies28.K28Z001.datum987 hm0) ⟨49404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum988 (mem247 Elkies28.K28Z001.datum988 hm1) ⟨49405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum989 (mem247 Elkies28.K28Z001.datum989 hm2) ⟨49406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141895

namespace Row141896
local instance : Fact (Nat.Prime 605221) := ⟨Elkies28.K28Z001.datum992.prime⟩
noncomputable def split : SplitData 605221 where
  t0 := Elkies28.K28Z001.datum992.translatedRoot
  t1 := Elkies28.K28Z001.datum993.translatedRoot
  t2 := Elkies28.K28Z001.datum994.translatedRoot
  exponent := Elkies28.K28Z001.datum992.exponent
  root0 := Elkies28.K28Z001.datum992.root
  root1 := Elkies28.K28Z001.datum993.root
  root2 := Elkies28.K28Z001.datum994.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49409, by decide⟩ ⟨49410, by decide⟩ ⟨49411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141896) = [(49409, 2), (49410, 2), (49411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum992 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum993 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum994 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum992 (mem247 Elkies28.K28Z001.datum992 hm0) ⟨49409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum993 (mem247 Elkies28.K28Z001.datum993 hm1) ⟨49410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum994 (mem247 Elkies28.K28Z001.datum994 hm2) ⟨49411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141896

namespace Row141897
local instance : Fact (Nat.Prime 605239) := ⟨Elkies28.K28Z001.datum996.prime⟩
noncomputable def split : SplitData 605239 where
  t0 := Elkies28.K28Z001.datum996.translatedRoot
  t1 := Elkies28.K28Z001.datum997.translatedRoot
  t2 := Elkies28.K28Z001.datum998.translatedRoot
  exponent := Elkies28.K28Z001.datum996.exponent
  root0 := Elkies28.K28Z001.datum996.root
  root1 := Elkies28.K28Z001.datum997.root
  root2 := Elkies28.K28Z001.datum998.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49413, by decide⟩ ⟨49414, by decide⟩ ⟨49415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141897) = [(49413, 2), (49414, 2), (49415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum996 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum997 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum998 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum996 (mem247 Elkies28.K28Z001.datum996 hm0) ⟨49413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum997 (mem247 Elkies28.K28Z001.datum997 hm1) ⟨49414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum998 (mem247 Elkies28.K28Z001.datum998 hm2) ⟨49415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141897

namespace Row141898
local instance : Fact (Nat.Prime 605249) := ⟨Elkies28.K28Z001.datum999.prime⟩
noncomputable def split : SplitData 605249 where
  t0 := Elkies28.K28Z001.datum999.translatedRoot
  t1 := Elkies28.K28Z002.datum000.translatedRoot
  t2 := Elkies28.K28Z002.datum001.translatedRoot
  exponent := Elkies28.K28Z001.datum999.exponent
  root0 := Elkies28.K28Z001.datum999.root
  root1 := Elkies28.K28Z002.datum000.root
  root2 := Elkies28.K28Z002.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49416, by decide⟩ ⟨49417, by decide⟩ ⟨49418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141898) = [(49416, 2), (49417, 2), (49418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum999 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum000 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum001 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum999 (mem247 Elkies28.K28Z001.datum999 hm0) ⟨49416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum000 (mem247 Elkies28.K28Z002.datum000 hm1) ⟨49417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum001 (mem247 Elkies28.K28Z002.datum001 hm2) ⟨49418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141898

namespace Row141899
local instance : Fact (Nat.Prime 605309) := ⟨Elkies28.K28Z002.datum003.prime⟩
noncomputable def split : SplitData 605309 where
  t0 := Elkies28.K28Z002.datum003.translatedRoot
  t1 := Elkies28.K28Z002.datum004.translatedRoot
  t2 := Elkies28.K28Z002.datum005.translatedRoot
  exponent := Elkies28.K28Z002.datum003.exponent
  root0 := Elkies28.K28Z002.datum003.root
  root1 := Elkies28.K28Z002.datum004.root
  root2 := Elkies28.K28Z002.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49420, by decide⟩ ⟨49421, by decide⟩ ⟨49422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141899) = [(49420, 2), (49421, 2), (49422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum003 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum004 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum005 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum003 (mem247 Elkies28.K28Z002.datum003 hm0) ⟨49420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum004 (mem247 Elkies28.K28Z002.datum004 hm1) ⟨49421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum005 (mem247 Elkies28.K28Z002.datum005 hm2) ⟨49422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141899

namespace Row141900
local instance : Fact (Nat.Prime 605329) := ⟨Elkies28.K28Z002.datum007.prime⟩
noncomputable def split : SplitData 605329 where
  t0 := Elkies28.K28Z002.datum007.translatedRoot
  t1 := Elkies28.K28Z002.datum008.translatedRoot
  t2 := Elkies28.K28Z002.datum009.translatedRoot
  exponent := Elkies28.K28Z002.datum007.exponent
  root0 := Elkies28.K28Z002.datum007.root
  root1 := Elkies28.K28Z002.datum008.root
  root2 := Elkies28.K28Z002.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49424, by decide⟩ ⟨49425, by decide⟩ ⟨49426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141900) = [(49424, 2), (49425, 2), (49426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum007 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum008 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum009 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum007 (mem247 Elkies28.K28Z002.datum007 hm0) ⟨49424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum008 (mem247 Elkies28.K28Z002.datum008 hm1) ⟨49425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum009 (mem247 Elkies28.K28Z002.datum009 hm2) ⟨49426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141900

namespace Row141901
local instance : Fact (Nat.Prime 605477) := ⟨Elkies28.K28Z002.datum015.prime⟩
noncomputable def split : SplitData 605477 where
  t0 := Elkies28.K28Z002.datum015.translatedRoot
  t1 := Elkies28.K28Z002.datum016.translatedRoot
  t2 := Elkies28.K28Z002.datum017.translatedRoot
  exponent := Elkies28.K28Z002.datum015.exponent
  root0 := Elkies28.K28Z002.datum015.root
  root1 := Elkies28.K28Z002.datum016.root
  root2 := Elkies28.K28Z002.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49432, by decide⟩ ⟨49433, by decide⟩ ⟨49434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141901) = [(49432, 2), (49433, 2), (49434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum015 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum016 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum017 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum015 (mem247 Elkies28.K28Z002.datum015 hm0) ⟨49432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum016 (mem247 Elkies28.K28Z002.datum016 hm1) ⟨49433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum017 (mem247 Elkies28.K28Z002.datum017 hm2) ⟨49434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141901

namespace Row141902
local instance : Fact (Nat.Prime 605573) := ⟨Elkies28.K28Z002.datum022.prime⟩
noncomputable def split : SplitData 605573 where
  t0 := Elkies28.K28Z002.datum022.translatedRoot
  t1 := Elkies28.K28Z002.datum023.translatedRoot
  t2 := Elkies28.K28Z002.datum024.translatedRoot
  exponent := Elkies28.K28Z002.datum022.exponent
  root0 := Elkies28.K28Z002.datum022.root
  root1 := Elkies28.K28Z002.datum023.root
  root2 := Elkies28.K28Z002.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49439, by decide⟩ ⟨49440, by decide⟩ ⟨49441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141902) = [(49439, 2), (49440, 2), (49441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum022 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum023 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum024 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum022 (mem247 Elkies28.K28Z002.datum022 hm0) ⟨49439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum023 (mem247 Elkies28.K28Z002.datum023 hm1) ⟨49440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum024 (mem247 Elkies28.K28Z002.datum024 hm2) ⟨49441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141902

namespace Row141903
local instance : Fact (Nat.Prime 605609) := ⟨Elkies28.K28Z002.datum028.prime⟩
noncomputable def split : SplitData 605609 where
  t0 := Elkies28.K28Z002.datum028.translatedRoot
  t1 := Elkies28.K28Z002.datum029.translatedRoot
  t2 := Elkies28.K28Z002.datum030.translatedRoot
  exponent := Elkies28.K28Z002.datum028.exponent
  root0 := Elkies28.K28Z002.datum028.root
  root1 := Elkies28.K28Z002.datum029.root
  root2 := Elkies28.K28Z002.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49445, by decide⟩ ⟨49446, by decide⟩ ⟨49447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141903) = [(49445, 2), (49446, 2), (49447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum028 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum029 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum030 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum028 (mem247 Elkies28.K28Z002.datum028 hm0) ⟨49445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum029 (mem247 Elkies28.K28Z002.datum029 hm1) ⟨49446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum030 (mem247 Elkies28.K28Z002.datum030 hm2) ⟨49447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141903

namespace Row141904
local instance : Fact (Nat.Prime 605707) := ⟨Elkies28.K28Z002.datum035.prime⟩
noncomputable def split : SplitData 605707 where
  t0 := Elkies28.K28Z002.datum035.translatedRoot
  t1 := Elkies28.K28Z002.datum036.translatedRoot
  t2 := Elkies28.K28Z002.datum037.translatedRoot
  exponent := Elkies28.K28Z002.datum035.exponent
  root0 := Elkies28.K28Z002.datum035.root
  root1 := Elkies28.K28Z002.datum036.root
  root2 := Elkies28.K28Z002.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49452, by decide⟩ ⟨49453, by decide⟩ ⟨49454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141904) = [(49452, 2), (49453, 2), (49454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum035 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum036 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum037 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum035 (mem247 Elkies28.K28Z002.datum035 hm0) ⟨49452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum036 (mem247 Elkies28.K28Z002.datum036 hm1) ⟨49453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum037 (mem247 Elkies28.K28Z002.datum037 hm2) ⟨49454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141904

namespace Row141905
local instance : Fact (Nat.Prime 605779) := ⟨Elkies28.K28Z002.datum038.prime⟩
noncomputable def split : SplitData 605779 where
  t0 := Elkies28.K28Z002.datum038.translatedRoot
  t1 := Elkies28.K28Z002.datum039.translatedRoot
  t2 := Elkies28.K28Z002.datum040.translatedRoot
  exponent := Elkies28.K28Z002.datum038.exponent
  root0 := Elkies28.K28Z002.datum038.root
  root1 := Elkies28.K28Z002.datum039.root
  root2 := Elkies28.K28Z002.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49455, by decide⟩ ⟨49456, by decide⟩ ⟨49457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141905) = [(49455, 2), (49456, 2), (49457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum038 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum039 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum040 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum038 (mem247 Elkies28.K28Z002.datum038 hm0) ⟨49455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum039 (mem247 Elkies28.K28Z002.datum039 hm1) ⟨49456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum040 (mem247 Elkies28.K28Z002.datum040 hm2) ⟨49457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141905

namespace Row141906
local instance : Fact (Nat.Prime 605861) := ⟨Elkies28.K28Z002.datum044.prime⟩
noncomputable def split : SplitData 605861 where
  t0 := Elkies28.K28Z002.datum044.translatedRoot
  t1 := Elkies28.K28Z002.datum045.translatedRoot
  t2 := Elkies28.K28Z002.datum046.translatedRoot
  exponent := Elkies28.K28Z002.datum044.exponent
  root0 := Elkies28.K28Z002.datum044.root
  root1 := Elkies28.K28Z002.datum045.root
  root2 := Elkies28.K28Z002.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49461, by decide⟩ ⟨49462, by decide⟩ ⟨49463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141906) = [(49461, 2), (49462, 2), (49463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum044 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum045 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum046 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum044 (mem247 Elkies28.K28Z002.datum044 hm0) ⟨49461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum045 (mem247 Elkies28.K28Z002.datum045 hm1) ⟨49462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum046 (mem247 Elkies28.K28Z002.datum046 hm2) ⟨49463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141906

namespace Row141907
local instance : Fact (Nat.Prime 605921) := ⟨Elkies28.K28Z002.datum050.prime⟩
noncomputable def split : SplitData 605921 where
  t0 := Elkies28.K28Z002.datum050.translatedRoot
  t1 := Elkies28.K28Z002.datum051.translatedRoot
  t2 := Elkies28.K28Z002.datum052.translatedRoot
  exponent := Elkies28.K28Z002.datum050.exponent
  root0 := Elkies28.K28Z002.datum050.root
  root1 := Elkies28.K28Z002.datum051.root
  root2 := Elkies28.K28Z002.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49467, by decide⟩ ⟨49468, by decide⟩ ⟨49469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141907) = [(49467, 2), (49468, 2), (49469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum050 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum051 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum052 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum050 (mem247 Elkies28.K28Z002.datum050 hm0) ⟨49467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum051 (mem247 Elkies28.K28Z002.datum051 hm1) ⟨49468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum052 (mem247 Elkies28.K28Z002.datum052 hm2) ⟨49469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141907

namespace Row141908
local instance : Fact (Nat.Prime 606173) := ⟨Elkies28.K28Z002.datum066.prime⟩
noncomputable def split : SplitData 606173 where
  t0 := Elkies28.K28Z002.datum066.translatedRoot
  t1 := Elkies28.K28Z002.datum067.translatedRoot
  t2 := Elkies28.K28Z002.datum068.translatedRoot
  exponent := Elkies28.K28Z002.datum066.exponent
  root0 := Elkies28.K28Z002.datum066.root
  root1 := Elkies28.K28Z002.datum067.root
  root2 := Elkies28.K28Z002.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49483, by decide⟩ ⟨49484, by decide⟩ ⟨49485, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141908) = [(49483, 2), (49484, 2), (49485, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum066 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum067 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum068 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum066 (mem247 Elkies28.K28Z002.datum066 hm0) ⟨49483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum067 (mem247 Elkies28.K28Z002.datum067 hm1) ⟨49484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum068 (mem247 Elkies28.K28Z002.datum068 hm2) ⟨49485, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141908

namespace Row141909
local instance : Fact (Nat.Prime 606223) := ⟨Elkies28.K28Z002.datum070.prime⟩
noncomputable def split : SplitData 606223 where
  t0 := Elkies28.K28Z002.datum070.translatedRoot
  t1 := Elkies28.K28Z002.datum071.translatedRoot
  t2 := Elkies28.K28Z002.datum072.translatedRoot
  exponent := Elkies28.K28Z002.datum070.exponent
  root0 := Elkies28.K28Z002.datum070.root
  root1 := Elkies28.K28Z002.datum071.root
  root2 := Elkies28.K28Z002.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49487, by decide⟩ ⟨49488, by decide⟩ ⟨49489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141909) = [(49487, 2), (49488, 2), (49489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum070 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum071 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum072 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum070 (mem247 Elkies28.K28Z002.datum070 hm0) ⟨49487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum071 (mem247 Elkies28.K28Z002.datum071 hm1) ⟨49488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum072 (mem247 Elkies28.K28Z002.datum072 hm2) ⟨49489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141909

namespace Row141910
local instance : Fact (Nat.Prime 606241) := ⟨Elkies28.K28Z002.datum073.prime⟩
noncomputable def split : SplitData 606241 where
  t0 := Elkies28.K28Z002.datum073.translatedRoot
  t1 := Elkies28.K28Z002.datum074.translatedRoot
  t2 := Elkies28.K28Z002.datum075.translatedRoot
  exponent := Elkies28.K28Z002.datum073.exponent
  root0 := Elkies28.K28Z002.datum073.root
  root1 := Elkies28.K28Z002.datum074.root
  root2 := Elkies28.K28Z002.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49490, by decide⟩ ⟨49491, by decide⟩ ⟨49492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141910) = [(49490, 2), (49491, 2), (49492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum073 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum074 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum075 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum073 (mem247 Elkies28.K28Z002.datum073 hm0) ⟨49490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum074 (mem247 Elkies28.K28Z002.datum074 hm1) ⟨49491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum075 (mem247 Elkies28.K28Z002.datum075 hm2) ⟨49492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141910

namespace Row141911
local instance : Fact (Nat.Prime 606251) := ⟨Elkies28.K28Z002.datum077.prime⟩
noncomputable def split : SplitData 606251 where
  t0 := Elkies28.K28Z002.datum077.translatedRoot
  t1 := Elkies28.K28Z002.datum078.translatedRoot
  t2 := Elkies28.K28Z002.datum079.translatedRoot
  exponent := Elkies28.K28Z002.datum077.exponent
  root0 := Elkies28.K28Z002.datum077.root
  root1 := Elkies28.K28Z002.datum078.root
  root2 := Elkies28.K28Z002.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49494, by decide⟩ ⟨49495, by decide⟩ ⟨49496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141911) = [(49494, 2), (49495, 2), (49496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum077 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum078 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum079 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum077 (mem247 Elkies28.K28Z002.datum077 hm0) ⟨49494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum078 (mem247 Elkies28.K28Z002.datum078 hm1) ⟨49495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum079 (mem247 Elkies28.K28Z002.datum079 hm2) ⟨49496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141911

namespace Row141912
local instance : Fact (Nat.Prime 606503) := ⟨Elkies28.K28Z002.datum085.prime⟩
noncomputable def split : SplitData 606503 where
  t0 := Elkies28.K28Z002.datum085.translatedRoot
  t1 := Elkies28.K28Z002.datum086.translatedRoot
  t2 := Elkies28.K28Z002.datum087.translatedRoot
  exponent := Elkies28.K28Z002.datum085.exponent
  root0 := Elkies28.K28Z002.datum085.root
  root1 := Elkies28.K28Z002.datum086.root
  root2 := Elkies28.K28Z002.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49502, by decide⟩ ⟨49503, by decide⟩ ⟨49504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141912) = [(49502, 2), (49503, 2), (49504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum085 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum086 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum087 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum085 (mem247 Elkies28.K28Z002.datum085 hm0) ⟨49502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum086 (mem247 Elkies28.K28Z002.datum086 hm1) ⟨49503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum087 (mem247 Elkies28.K28Z002.datum087 hm2) ⟨49504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141912

namespace Row141913
local instance : Fact (Nat.Prime 606581) := ⟨Elkies28.K28Z002.datum091.prime⟩
noncomputable def split : SplitData 606581 where
  t0 := Elkies28.K28Z002.datum091.translatedRoot
  t1 := Elkies28.K28Z002.datum092.translatedRoot
  t2 := Elkies28.K28Z002.datum093.translatedRoot
  exponent := Elkies28.K28Z002.datum091.exponent
  root0 := Elkies28.K28Z002.datum091.root
  root1 := Elkies28.K28Z002.datum092.root
  root2 := Elkies28.K28Z002.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49508, by decide⟩ ⟨49509, by decide⟩ ⟨49510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141913) = [(49508, 2), (49509, 2), (49510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum091 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum092 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum093 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum091 (mem247 Elkies28.K28Z002.datum091 hm0) ⟨49508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum092 (mem247 Elkies28.K28Z002.datum092 hm1) ⟨49509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum093 (mem247 Elkies28.K28Z002.datum093 hm2) ⟨49510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141913

namespace Row141914
local instance : Fact (Nat.Prime 606857) := ⟨Elkies28.K28Z002.datum103.prime⟩
noncomputable def split : SplitData 606857 where
  t0 := Elkies28.K28Z002.datum103.translatedRoot
  t1 := Elkies28.K28Z002.datum104.translatedRoot
  t2 := Elkies28.K28Z002.datum105.translatedRoot
  exponent := Elkies28.K28Z002.datum103.exponent
  root0 := Elkies28.K28Z002.datum103.root
  root1 := Elkies28.K28Z002.datum104.root
  root2 := Elkies28.K28Z002.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49520, by decide⟩ ⟨49521, by decide⟩ ⟨49522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141914) = [(49520, 2), (49521, 2), (49522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum103 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum104 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum105 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum103 (mem247 Elkies28.K28Z002.datum103 hm0) ⟨49520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum104 (mem247 Elkies28.K28Z002.datum104 hm1) ⟨49521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum105 (mem247 Elkies28.K28Z002.datum105 hm2) ⟨49522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141914

namespace Row141915
local instance : Fact (Nat.Prime 607003) := ⟨Elkies28.K28Z002.datum112.prime⟩
noncomputable def split : SplitData 607003 where
  t0 := Elkies28.K28Z002.datum112.translatedRoot
  t1 := Elkies28.K28Z002.datum113.translatedRoot
  t2 := Elkies28.K28Z002.datum114.translatedRoot
  exponent := Elkies28.K28Z002.datum112.exponent
  root0 := Elkies28.K28Z002.datum112.root
  root1 := Elkies28.K28Z002.datum113.root
  root2 := Elkies28.K28Z002.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49529, by decide⟩ ⟨49530, by decide⟩ ⟨49531, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141915) = [(49529, 2), (49530, 2), (49531, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum112 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum113 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum114 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum112 (mem247 Elkies28.K28Z002.datum112 hm0) ⟨49529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum113 (mem247 Elkies28.K28Z002.datum113 hm1) ⟨49530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum114 (mem247 Elkies28.K28Z002.datum114 hm2) ⟨49531, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141915

namespace Row141916
local instance : Fact (Nat.Prime 607129) := ⟨Elkies28.K28Z002.datum123.prime⟩
noncomputable def split : SplitData 607129 where
  t0 := Elkies28.K28Z002.datum123.translatedRoot
  t1 := Elkies28.K28Z002.datum124.translatedRoot
  t2 := Elkies28.K28Z002.datum125.translatedRoot
  exponent := Elkies28.K28Z002.datum123.exponent
  root0 := Elkies28.K28Z002.datum123.root
  root1 := Elkies28.K28Z002.datum124.root
  root2 := Elkies28.K28Z002.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49540, by decide⟩ ⟨49541, by decide⟩ ⟨49542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141916) = [(49540, 2), (49541, 2), (49542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum123 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum124 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum125 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum123 (mem247 Elkies28.K28Z002.datum123 hm0) ⟨49540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum124 (mem247 Elkies28.K28Z002.datum124 hm1) ⟨49541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum125 (mem247 Elkies28.K28Z002.datum125 hm2) ⟨49542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141916

namespace Row141917
local instance : Fact (Nat.Prime 607153) := ⟨Elkies28.K28Z002.datum126.prime⟩
noncomputable def split : SplitData 607153 where
  t0 := Elkies28.K28Z002.datum126.translatedRoot
  t1 := Elkies28.K28Z002.datum127.translatedRoot
  t2 := Elkies28.K28Z002.datum128.translatedRoot
  exponent := Elkies28.K28Z002.datum126.exponent
  root0 := Elkies28.K28Z002.datum126.root
  root1 := Elkies28.K28Z002.datum127.root
  root2 := Elkies28.K28Z002.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49543, by decide⟩ ⟨49544, by decide⟩ ⟨49545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141917) = [(49543, 2), (49544, 2), (49545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum126 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum127 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum128 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum126 (mem247 Elkies28.K28Z002.datum126 hm0) ⟨49543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum127 (mem247 Elkies28.K28Z002.datum127 hm1) ⟨49544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum128 (mem247 Elkies28.K28Z002.datum128 hm2) ⟨49545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141917

namespace Row141918
local instance : Fact (Nat.Prime 607253) := ⟨Elkies28.K28Z002.datum133.prime⟩
noncomputable def split : SplitData 607253 where
  t0 := Elkies28.K28Z002.datum133.translatedRoot
  t1 := Elkies28.K28Z002.datum134.translatedRoot
  t2 := Elkies28.K28Z002.datum135.translatedRoot
  exponent := Elkies28.K28Z002.datum133.exponent
  root0 := Elkies28.K28Z002.datum133.root
  root1 := Elkies28.K28Z002.datum134.root
  root2 := Elkies28.K28Z002.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49550, by decide⟩ ⟨49551, by decide⟩ ⟨49552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141918) = [(49550, 2), (49551, 2), (49552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum133 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum134 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum135 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum133 (mem247 Elkies28.K28Z002.datum133 hm0) ⟨49550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum134 (mem247 Elkies28.K28Z002.datum134 hm1) ⟨49551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum135 (mem247 Elkies28.K28Z002.datum135 hm2) ⟨49552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141918

namespace Row141919
local instance : Fact (Nat.Prime 607301) := ⟨Elkies28.K28Z002.datum137.prime⟩
noncomputable def split : SplitData 607301 where
  t0 := Elkies28.K28Z002.datum137.translatedRoot
  t1 := Elkies28.K28Z002.datum138.translatedRoot
  t2 := Elkies28.K28Z002.datum139.translatedRoot
  exponent := Elkies28.K28Z002.datum137.exponent
  root0 := Elkies28.K28Z002.datum137.root
  root1 := Elkies28.K28Z002.datum138.root
  root2 := Elkies28.K28Z002.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49554, by decide⟩ ⟨49555, by decide⟩ ⟨49556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141919) = [(49554, 2), (49555, 2), (49556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum137 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum138 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum139 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum137 (mem247 Elkies28.K28Z002.datum137 hm0) ⟨49554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum138 (mem247 Elkies28.K28Z002.datum138 hm1) ⟨49555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum139 (mem247 Elkies28.K28Z002.datum139 hm2) ⟨49556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141919

namespace Row141920
local instance : Fact (Nat.Prime 607471) := ⟨Elkies28.K28Z002.datum149.prime⟩
noncomputable def split : SplitData 607471 where
  t0 := Elkies28.K28Z002.datum149.translatedRoot
  t1 := Elkies28.K28Z002.datum150.translatedRoot
  t2 := Elkies28.K28Z002.datum151.translatedRoot
  exponent := Elkies28.K28Z002.datum149.exponent
  root0 := Elkies28.K28Z002.datum149.root
  root1 := Elkies28.K28Z002.datum150.root
  root2 := Elkies28.K28Z002.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49566, by decide⟩ ⟨49567, by decide⟩ ⟨49568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141920) = [(49566, 2), (49567, 2), (49568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum149 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum150 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum151 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum149 (mem247 Elkies28.K28Z002.datum149 hm0) ⟨49566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum150 (mem247 Elkies28.K28Z002.datum150 hm1) ⟨49567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum151 (mem247 Elkies28.K28Z002.datum151 hm2) ⟨49568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141920

namespace Row141921
local instance : Fact (Nat.Prime 607549) := ⟨Elkies28.K28Z002.datum153.prime⟩
noncomputable def split : SplitData 607549 where
  t0 := Elkies28.K28Z002.datum153.translatedRoot
  t1 := Elkies28.K28Z002.datum154.translatedRoot
  t2 := Elkies28.K28Z002.datum155.translatedRoot
  exponent := Elkies28.K28Z002.datum153.exponent
  root0 := Elkies28.K28Z002.datum153.root
  root1 := Elkies28.K28Z002.datum154.root
  root2 := Elkies28.K28Z002.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49570, by decide⟩ ⟨49571, by decide⟩ ⟨49572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141921) = [(49570, 2), (49571, 2), (49572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum153 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum154 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum155 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum153 (mem247 Elkies28.K28Z002.datum153 hm0) ⟨49570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum154 (mem247 Elkies28.K28Z002.datum154 hm1) ⟨49571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum155 (mem247 Elkies28.K28Z002.datum155 hm2) ⟨49572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141921

namespace Row141922
local instance : Fact (Nat.Prime 607627) := ⟨Elkies28.K28Z002.datum157.prime⟩
noncomputable def split : SplitData 607627 where
  t0 := Elkies28.K28Z002.datum157.translatedRoot
  t1 := Elkies28.K28Z002.datum158.translatedRoot
  t2 := Elkies28.K28Z002.datum159.translatedRoot
  exponent := Elkies28.K28Z002.datum157.exponent
  root0 := Elkies28.K28Z002.datum157.root
  root1 := Elkies28.K28Z002.datum158.root
  root2 := Elkies28.K28Z002.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49574, by decide⟩ ⟨49575, by decide⟩ ⟨49576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141922) = [(49574, 2), (49575, 2), (49576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum157 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum158 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum159 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum157 (mem247 Elkies28.K28Z002.datum157 hm0) ⟨49574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum158 (mem247 Elkies28.K28Z002.datum158 hm1) ⟨49575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum159 (mem247 Elkies28.K28Z002.datum159 hm2) ⟨49576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141922

namespace Row141923
local instance : Fact (Nat.Prime 607951) := ⟨Elkies28.K28Z002.datum178.prime⟩
noncomputable def split : SplitData 607951 where
  t0 := Elkies28.K28Z002.datum178.translatedRoot
  t1 := Elkies28.K28Z002.datum179.translatedRoot
  t2 := Elkies28.K28Z002.datum180.translatedRoot
  exponent := Elkies28.K28Z002.datum178.exponent
  root0 := Elkies28.K28Z002.datum178.root
  root1 := Elkies28.K28Z002.datum179.root
  root2 := Elkies28.K28Z002.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49595, by decide⟩ ⟨49596, by decide⟩ ⟨49597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141923) = [(49595, 2), (49596, 2), (49597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum178 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum179 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum180 ∈ Elkies28.K28C247.rawData := by simp [Elkies28.K28C247.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum178 (mem247 Elkies28.K28Z002.datum178 hm0) ⟨49595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum179 (mem247 Elkies28.K28Z002.datum179 hm1) ⟨49596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum180 (mem247 Elkies28.K28Z002.datum180 hm2) ⟨49597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141923

namespace Row141924
local instance : Fact (Nat.Prime 608087) := ⟨Elkies28.K28Z002.datum185.prime⟩
noncomputable def split : SplitData 608087 where
  t0 := Elkies28.K28Z002.datum185.translatedRoot
  t1 := Elkies28.K28Z002.datum186.translatedRoot
  t2 := Elkies28.K28Z002.datum187.translatedRoot
  exponent := Elkies28.K28Z002.datum185.exponent
  root0 := Elkies28.K28Z002.datum185.root
  root1 := Elkies28.K28Z002.datum186.root
  root2 := Elkies28.K28Z002.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49602, by decide⟩ ⟨49603, by decide⟩ ⟨49604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141924) = [(49602, 2), (49603, 2), (49604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum185 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum186 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum187 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum185 (mem248 Elkies28.K28Z002.datum185 hm0) ⟨49602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum186 (mem248 Elkies28.K28Z002.datum186 hm1) ⟨49603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum187 (mem248 Elkies28.K28Z002.datum187 hm2) ⟨49604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141924

namespace Row141925
local instance : Fact (Nat.Prime 608117) := ⟨Elkies28.K28Z002.datum189.prime⟩
noncomputable def split : SplitData 608117 where
  t0 := Elkies28.K28Z002.datum189.translatedRoot
  t1 := Elkies28.K28Z002.datum190.translatedRoot
  t2 := Elkies28.K28Z002.datum191.translatedRoot
  exponent := Elkies28.K28Z002.datum189.exponent
  root0 := Elkies28.K28Z002.datum189.root
  root1 := Elkies28.K28Z002.datum190.root
  root2 := Elkies28.K28Z002.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49606, by decide⟩ ⟨49607, by decide⟩ ⟨49608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141925) = [(49606, 2), (49607, 2), (49608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum189 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum190 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum191 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum189 (mem248 Elkies28.K28Z002.datum189 hm0) ⟨49606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum190 (mem248 Elkies28.K28Z002.datum190 hm1) ⟨49607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum191 (mem248 Elkies28.K28Z002.datum191 hm2) ⟨49608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141925

namespace Row141926
local instance : Fact (Nat.Prime 608177) := ⟨Elkies28.K28Z002.datum194.prime⟩
noncomputable def split : SplitData 608177 where
  t0 := Elkies28.K28Z002.datum194.translatedRoot
  t1 := Elkies28.K28Z002.datum195.translatedRoot
  t2 := Elkies28.K28Z002.datum196.translatedRoot
  exponent := Elkies28.K28Z002.datum194.exponent
  root0 := Elkies28.K28Z002.datum194.root
  root1 := Elkies28.K28Z002.datum195.root
  root2 := Elkies28.K28Z002.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49611, by decide⟩ ⟨49612, by decide⟩ ⟨49613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141926) = [(49611, 2), (49612, 2), (49613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum194 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum195 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum196 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum194 (mem248 Elkies28.K28Z002.datum194 hm0) ⟨49611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum195 (mem248 Elkies28.K28Z002.datum195 hm1) ⟨49612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum196 (mem248 Elkies28.K28Z002.datum196 hm2) ⟨49613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141926

namespace Row141927
local instance : Fact (Nat.Prime 608269) := ⟨Elkies28.K28Z002.datum197.prime⟩
noncomputable def split : SplitData 608269 where
  t0 := Elkies28.K28Z002.datum197.translatedRoot
  t1 := Elkies28.K28Z002.datum198.translatedRoot
  t2 := Elkies28.K28Z002.datum199.translatedRoot
  exponent := Elkies28.K28Z002.datum197.exponent
  root0 := Elkies28.K28Z002.datum197.root
  root1 := Elkies28.K28Z002.datum198.root
  root2 := Elkies28.K28Z002.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49614, by decide⟩ ⟨49615, by decide⟩ ⟨49616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141927) = [(49614, 2), (49615, 2), (49616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum197 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum198 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum199 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum197 (mem248 Elkies28.K28Z002.datum197 hm0) ⟨49614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum198 (mem248 Elkies28.K28Z002.datum198 hm1) ⟨49615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum199 (mem248 Elkies28.K28Z002.datum199 hm2) ⟨49616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141927

namespace Row141928
local instance : Fact (Nat.Prime 608357) := ⟨Elkies28.K28Z002.datum202.prime⟩
noncomputable def split : SplitData 608357 where
  t0 := Elkies28.K28Z002.datum202.translatedRoot
  t1 := Elkies28.K28Z002.datum203.translatedRoot
  t2 := Elkies28.K28Z002.datum204.translatedRoot
  exponent := Elkies28.K28Z002.datum202.exponent
  root0 := Elkies28.K28Z002.datum202.root
  root1 := Elkies28.K28Z002.datum203.root
  root2 := Elkies28.K28Z002.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49619, by decide⟩ ⟨49620, by decide⟩ ⟨49621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141928) = [(49619, 2), (49620, 2), (49621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum202 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum203 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum204 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum202 (mem248 Elkies28.K28Z002.datum202 hm0) ⟨49619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum203 (mem248 Elkies28.K28Z002.datum203 hm1) ⟨49620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum204 (mem248 Elkies28.K28Z002.datum204 hm2) ⟨49621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141928

namespace Row141929
local instance : Fact (Nat.Prime 608359) := ⟨Elkies28.K28Z002.datum205.prime⟩
noncomputable def split : SplitData 608359 where
  t0 := Elkies28.K28Z002.datum205.translatedRoot
  t1 := Elkies28.K28Z002.datum206.translatedRoot
  t2 := Elkies28.K28Z002.datum207.translatedRoot
  exponent := Elkies28.K28Z002.datum205.exponent
  root0 := Elkies28.K28Z002.datum205.root
  root1 := Elkies28.K28Z002.datum206.root
  root2 := Elkies28.K28Z002.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49622, by decide⟩ ⟨49623, by decide⟩ ⟨49624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141929) = [(49622, 2), (49623, 2), (49624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum205 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum206 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum207 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum205 (mem248 Elkies28.K28Z002.datum205 hm0) ⟨49622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum206 (mem248 Elkies28.K28Z002.datum206 hm1) ⟨49623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum207 (mem248 Elkies28.K28Z002.datum207 hm2) ⟨49624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141929

namespace Row141930
local instance : Fact (Nat.Prime 608431) := ⟨Elkies28.K28Z002.datum213.prime⟩
noncomputable def split : SplitData 608431 where
  t0 := Elkies28.K28Z002.datum213.translatedRoot
  t1 := Elkies28.K28Z002.datum214.translatedRoot
  t2 := Elkies28.K28Z002.datum215.translatedRoot
  exponent := Elkies28.K28Z002.datum213.exponent
  root0 := Elkies28.K28Z002.datum213.root
  root1 := Elkies28.K28Z002.datum214.root
  root2 := Elkies28.K28Z002.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49630, by decide⟩ ⟨49631, by decide⟩ ⟨49632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141930) = [(49630, 2), (49631, 2), (49632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum213 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum214 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum215 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum213 (mem248 Elkies28.K28Z002.datum213 hm0) ⟨49630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum214 (mem248 Elkies28.K28Z002.datum214 hm1) ⟨49631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum215 (mem248 Elkies28.K28Z002.datum215 hm2) ⟨49632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141930

namespace Row141931
local instance : Fact (Nat.Prime 608677) := ⟨Elkies28.K28Z002.datum230.prime⟩
noncomputable def split : SplitData 608677 where
  t0 := Elkies28.K28Z002.datum230.translatedRoot
  t1 := Elkies28.K28Z002.datum231.translatedRoot
  t2 := Elkies28.K28Z002.datum232.translatedRoot
  exponent := Elkies28.K28Z002.datum230.exponent
  root0 := Elkies28.K28Z002.datum230.root
  root1 := Elkies28.K28Z002.datum231.root
  root2 := Elkies28.K28Z002.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49647, by decide⟩ ⟨49648, by decide⟩ ⟨49649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141931) = [(49647, 2), (49648, 2), (49649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum230 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum231 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum232 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum230 (mem248 Elkies28.K28Z002.datum230 hm0) ⟨49647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum231 (mem248 Elkies28.K28Z002.datum231 hm1) ⟨49648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum232 (mem248 Elkies28.K28Z002.datum232 hm2) ⟨49649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141931

namespace Row141932
local instance : Fact (Nat.Prime 608737) := ⟨Elkies28.K28Z002.datum233.prime⟩
noncomputable def split : SplitData 608737 where
  t0 := Elkies28.K28Z002.datum233.translatedRoot
  t1 := Elkies28.K28Z002.datum234.translatedRoot
  t2 := Elkies28.K28Z002.datum235.translatedRoot
  exponent := Elkies28.K28Z002.datum233.exponent
  root0 := Elkies28.K28Z002.datum233.root
  root1 := Elkies28.K28Z002.datum234.root
  root2 := Elkies28.K28Z002.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49650, by decide⟩ ⟨49651, by decide⟩ ⟨49652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141932) = [(49650, 2), (49651, 2), (49652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum233 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum234 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum235 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum233 (mem248 Elkies28.K28Z002.datum233 hm0) ⟨49650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum234 (mem248 Elkies28.K28Z002.datum234 hm1) ⟨49651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum235 (mem248 Elkies28.K28Z002.datum235 hm2) ⟨49652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141932

namespace Row141933
local instance : Fact (Nat.Prime 608843) := ⟨Elkies28.K28Z002.datum239.prime⟩
noncomputable def split : SplitData 608843 where
  t0 := Elkies28.K28Z002.datum239.translatedRoot
  t1 := Elkies28.K28Z002.datum240.translatedRoot
  t2 := Elkies28.K28Z002.datum241.translatedRoot
  exponent := Elkies28.K28Z002.datum239.exponent
  root0 := Elkies28.K28Z002.datum239.root
  root1 := Elkies28.K28Z002.datum240.root
  root2 := Elkies28.K28Z002.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49656, by decide⟩ ⟨49657, by decide⟩ ⟨49658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141933) = [(49656, 2), (49657, 2), (49658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum239 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum240 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum241 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum239 (mem248 Elkies28.K28Z002.datum239 hm0) ⟨49656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum240 (mem248 Elkies28.K28Z002.datum240 hm1) ⟨49657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum241 (mem248 Elkies28.K28Z002.datum241 hm2) ⟨49658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141933

namespace Row141934
local instance : Fact (Nat.Prime 608897) := ⟨Elkies28.K28Z002.datum245.prime⟩
noncomputable def split : SplitData 608897 where
  t0 := Elkies28.K28Z002.datum245.translatedRoot
  t1 := Elkies28.K28Z002.datum246.translatedRoot
  t2 := Elkies28.K28Z002.datum247.translatedRoot
  exponent := Elkies28.K28Z002.datum245.exponent
  root0 := Elkies28.K28Z002.datum245.root
  root1 := Elkies28.K28Z002.datum246.root
  root2 := Elkies28.K28Z002.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49662, by decide⟩ ⟨49663, by decide⟩ ⟨49664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141934) = [(49662, 2), (49663, 2), (49664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum245 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum246 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum247 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum245 (mem248 Elkies28.K28Z002.datum245 hm0) ⟨49662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum246 (mem248 Elkies28.K28Z002.datum246 hm1) ⟨49663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum247 (mem248 Elkies28.K28Z002.datum247 hm2) ⟨49664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141934

namespace Row141935
local instance : Fact (Nat.Prime 608899) := ⟨Elkies28.K28Z002.datum248.prime⟩
noncomputable def split : SplitData 608899 where
  t0 := Elkies28.K28Z002.datum248.translatedRoot
  t1 := Elkies28.K28Z002.datum249.translatedRoot
  t2 := Elkies28.K28Z002.datum250.translatedRoot
  exponent := Elkies28.K28Z002.datum248.exponent
  root0 := Elkies28.K28Z002.datum248.root
  root1 := Elkies28.K28Z002.datum249.root
  root2 := Elkies28.K28Z002.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49665, by decide⟩ ⟨49666, by decide⟩ ⟨49667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141935) = [(49665, 2), (49666, 2), (49667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum248 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum249 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum250 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum248 (mem248 Elkies28.K28Z002.datum248 hm0) ⟨49665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum249 (mem248 Elkies28.K28Z002.datum249 hm1) ⟨49666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum250 (mem248 Elkies28.K28Z002.datum250 hm2) ⟨49667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141935

namespace Row141936
local instance : Fact (Nat.Prime 608987) := ⟨Elkies28.K28Z002.datum253.prime⟩
noncomputable def split : SplitData 608987 where
  t0 := Elkies28.K28Z002.datum253.translatedRoot
  t1 := Elkies28.K28Z002.datum254.translatedRoot
  t2 := Elkies28.K28Z002.datum255.translatedRoot
  exponent := Elkies28.K28Z002.datum253.exponent
  root0 := Elkies28.K28Z002.datum253.root
  root1 := Elkies28.K28Z002.datum254.root
  root2 := Elkies28.K28Z002.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49670, by decide⟩ ⟨49671, by decide⟩ ⟨49672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141936) = [(49670, 2), (49671, 2), (49672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum253 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum254 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum255 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum253 (mem248 Elkies28.K28Z002.datum253 hm0) ⟨49670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum254 (mem248 Elkies28.K28Z002.datum254 hm1) ⟨49671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum255 (mem248 Elkies28.K28Z002.datum255 hm2) ⟨49672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141936

namespace Row141937
local instance : Fact (Nat.Prime 609079) := ⟨Elkies28.K28Z002.datum259.prime⟩
noncomputable def split : SplitData 609079 where
  t0 := Elkies28.K28Z002.datum259.translatedRoot
  t1 := Elkies28.K28Z002.datum260.translatedRoot
  t2 := Elkies28.K28Z002.datum261.translatedRoot
  exponent := Elkies28.K28Z002.datum259.exponent
  root0 := Elkies28.K28Z002.datum259.root
  root1 := Elkies28.K28Z002.datum260.root
  root2 := Elkies28.K28Z002.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49676, by decide⟩ ⟨49677, by decide⟩ ⟨49678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141937) = [(49676, 2), (49677, 2), (49678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum259 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum260 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum261 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum259 (mem248 Elkies28.K28Z002.datum259 hm0) ⟨49676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum260 (mem248 Elkies28.K28Z002.datum260 hm1) ⟨49677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum261 (mem248 Elkies28.K28Z002.datum261 hm2) ⟨49678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141937

namespace Row141938
local instance : Fact (Nat.Prime 609107) := ⟨Elkies28.K28Z002.datum262.prime⟩
noncomputable def split : SplitData 609107 where
  t0 := Elkies28.K28Z002.datum262.translatedRoot
  t1 := Elkies28.K28Z002.datum263.translatedRoot
  t2 := Elkies28.K28Z002.datum264.translatedRoot
  exponent := Elkies28.K28Z002.datum262.exponent
  root0 := Elkies28.K28Z002.datum262.root
  root1 := Elkies28.K28Z002.datum263.root
  root2 := Elkies28.K28Z002.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49679, by decide⟩ ⟨49680, by decide⟩ ⟨49681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141938) = [(49679, 2), (49680, 2), (49681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum262 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum263 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum264 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum262 (mem248 Elkies28.K28Z002.datum262 hm0) ⟨49679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum263 (mem248 Elkies28.K28Z002.datum263 hm1) ⟨49680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum264 (mem248 Elkies28.K28Z002.datum264 hm2) ⟨49681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141938

namespace Row141939
local instance : Fact (Nat.Prime 609143) := ⟨Elkies28.K28Z002.datum266.prime⟩
noncomputable def split : SplitData 609143 where
  t0 := Elkies28.K28Z002.datum266.translatedRoot
  t1 := Elkies28.K28Z002.datum267.translatedRoot
  t2 := Elkies28.K28Z002.datum268.translatedRoot
  exponent := Elkies28.K28Z002.datum266.exponent
  root0 := Elkies28.K28Z002.datum266.root
  root1 := Elkies28.K28Z002.datum267.root
  root2 := Elkies28.K28Z002.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49683, by decide⟩ ⟨49684, by decide⟩ ⟨49685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141939) = [(49683, 2), (49684, 2), (49685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum266 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum267 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum268 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum266 (mem248 Elkies28.K28Z002.datum266 hm0) ⟨49683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum267 (mem248 Elkies28.K28Z002.datum267 hm1) ⟨49684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum268 (mem248 Elkies28.K28Z002.datum268 hm2) ⟨49685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141939

namespace Row141940
local instance : Fact (Nat.Prime 609209) := ⟨Elkies28.K28Z002.datum272.prime⟩
noncomputable def split : SplitData 609209 where
  t0 := Elkies28.K28Z002.datum272.translatedRoot
  t1 := Elkies28.K28Z002.datum273.translatedRoot
  t2 := Elkies28.K28Z002.datum274.translatedRoot
  exponent := Elkies28.K28Z002.datum272.exponent
  root0 := Elkies28.K28Z002.datum272.root
  root1 := Elkies28.K28Z002.datum273.root
  root2 := Elkies28.K28Z002.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49689, by decide⟩ ⟨49690, by decide⟩ ⟨49691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141940) = [(49689, 2), (49690, 2), (49691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum272 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum273 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum274 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum272 (mem248 Elkies28.K28Z002.datum272 hm0) ⟨49689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum273 (mem248 Elkies28.K28Z002.datum273 hm1) ⟨49690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum274 (mem248 Elkies28.K28Z002.datum274 hm2) ⟨49691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141940

namespace Row141941
local instance : Fact (Nat.Prime 609241) := ⟨Elkies28.K28Z002.datum277.prime⟩
noncomputable def split : SplitData 609241 where
  t0 := Elkies28.K28Z002.datum277.translatedRoot
  t1 := Elkies28.K28Z002.datum278.translatedRoot
  t2 := Elkies28.K28Z002.datum279.translatedRoot
  exponent := Elkies28.K28Z002.datum277.exponent
  root0 := Elkies28.K28Z002.datum277.root
  root1 := Elkies28.K28Z002.datum278.root
  root2 := Elkies28.K28Z002.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49694, by decide⟩ ⟨49695, by decide⟩ ⟨49696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141941) = [(49694, 2), (49695, 2), (49696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum277 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum278 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum279 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum277 (mem248 Elkies28.K28Z002.datum277 hm0) ⟨49694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum278 (mem248 Elkies28.K28Z002.datum278 hm1) ⟨49695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum279 (mem248 Elkies28.K28Z002.datum279 hm2) ⟨49696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141941

namespace Row141942
local instance : Fact (Nat.Prime 609289) := ⟨Elkies28.K28Z002.datum282.prime⟩
noncomputable def split : SplitData 609289 where
  t0 := Elkies28.K28Z002.datum282.translatedRoot
  t1 := Elkies28.K28Z002.datum283.translatedRoot
  t2 := Elkies28.K28Z002.datum284.translatedRoot
  exponent := Elkies28.K28Z002.datum282.exponent
  root0 := Elkies28.K28Z002.datum282.root
  root1 := Elkies28.K28Z002.datum283.root
  root2 := Elkies28.K28Z002.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49699, by decide⟩ ⟨49700, by decide⟩ ⟨49701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141942) = [(49699, 2), (49700, 2), (49701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum282 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum283 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum284 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum282 (mem248 Elkies28.K28Z002.datum282 hm0) ⟨49699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum283 (mem248 Elkies28.K28Z002.datum283 hm1) ⟨49700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum284 (mem248 Elkies28.K28Z002.datum284 hm2) ⟨49701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141942

namespace Row141943
local instance : Fact (Nat.Prime 609337) := ⟨Elkies28.K28Z002.datum286.prime⟩
noncomputable def split : SplitData 609337 where
  t0 := Elkies28.K28Z002.datum286.translatedRoot
  t1 := Elkies28.K28Z002.datum287.translatedRoot
  t2 := Elkies28.K28Z002.datum288.translatedRoot
  exponent := Elkies28.K28Z002.datum286.exponent
  root0 := Elkies28.K28Z002.datum286.root
  root1 := Elkies28.K28Z002.datum287.root
  root2 := Elkies28.K28Z002.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49703, by decide⟩ ⟨49704, by decide⟩ ⟨49705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141943) = [(49703, 2), (49704, 2), (49705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum286 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum287 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum288 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum286 (mem248 Elkies28.K28Z002.datum286 hm0) ⟨49703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum287 (mem248 Elkies28.K28Z002.datum287 hm1) ⟨49704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum288 (mem248 Elkies28.K28Z002.datum288 hm2) ⟨49705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141943

namespace Row141944
local instance : Fact (Nat.Prime 609407) := ⟨Elkies28.K28Z002.datum292.prime⟩
noncomputable def split : SplitData 609407 where
  t0 := Elkies28.K28Z002.datum292.translatedRoot
  t1 := Elkies28.K28Z002.datum293.translatedRoot
  t2 := Elkies28.K28Z002.datum294.translatedRoot
  exponent := Elkies28.K28Z002.datum292.exponent
  root0 := Elkies28.K28Z002.datum292.root
  root1 := Elkies28.K28Z002.datum293.root
  root2 := Elkies28.K28Z002.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49709, by decide⟩ ⟨49710, by decide⟩ ⟨49711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141944) = [(49709, 2), (49710, 2), (49711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum292 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum293 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum294 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum292 (mem248 Elkies28.K28Z002.datum292 hm0) ⟨49709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum293 (mem248 Elkies28.K28Z002.datum293 hm1) ⟨49710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum294 (mem248 Elkies28.K28Z002.datum294 hm2) ⟨49711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141944

namespace Row141945
local instance : Fact (Nat.Prime 609487) := ⟨Elkies28.K28Z002.datum299.prime⟩
noncomputable def split : SplitData 609487 where
  t0 := Elkies28.K28Z002.datum299.translatedRoot
  t1 := Elkies28.K28Z002.datum300.translatedRoot
  t2 := Elkies28.K28Z002.datum301.translatedRoot
  exponent := Elkies28.K28Z002.datum299.exponent
  root0 := Elkies28.K28Z002.datum299.root
  root1 := Elkies28.K28Z002.datum300.root
  root2 := Elkies28.K28Z002.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49716, by decide⟩ ⟨49717, by decide⟩ ⟨49718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141945) = [(49716, 2), (49717, 2), (49718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum299 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum300 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum301 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum299 (mem248 Elkies28.K28Z002.datum299 hm0) ⟨49716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum300 (mem248 Elkies28.K28Z002.datum300 hm1) ⟨49717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum301 (mem248 Elkies28.K28Z002.datum301 hm2) ⟨49718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141945

namespace Row141946
local instance : Fact (Nat.Prime 609527) := ⟨Elkies28.K28Z002.datum304.prime⟩
noncomputable def split : SplitData 609527 where
  t0 := Elkies28.K28Z002.datum304.translatedRoot
  t1 := Elkies28.K28Z002.datum305.translatedRoot
  t2 := Elkies28.K28Z002.datum306.translatedRoot
  exponent := Elkies28.K28Z002.datum304.exponent
  root0 := Elkies28.K28Z002.datum304.root
  root1 := Elkies28.K28Z002.datum305.root
  root2 := Elkies28.K28Z002.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49721, by decide⟩ ⟨49722, by decide⟩ ⟨49723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141946) = [(49721, 2), (49722, 2), (49723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum304 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum305 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum306 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum304 (mem248 Elkies28.K28Z002.datum304 hm0) ⟨49721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum305 (mem248 Elkies28.K28Z002.datum305 hm1) ⟨49722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum306 (mem248 Elkies28.K28Z002.datum306 hm2) ⟨49723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141946

namespace Row141947
local instance : Fact (Nat.Prime 609593) := ⟨Elkies28.K28Z002.datum308.prime⟩
noncomputable def split : SplitData 609593 where
  t0 := Elkies28.K28Z002.datum308.translatedRoot
  t1 := Elkies28.K28Z002.datum309.translatedRoot
  t2 := Elkies28.K28Z002.datum310.translatedRoot
  exponent := Elkies28.K28Z002.datum308.exponent
  root0 := Elkies28.K28Z002.datum308.root
  root1 := Elkies28.K28Z002.datum309.root
  root2 := Elkies28.K28Z002.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49725, by decide⟩ ⟨49726, by decide⟩ ⟨49727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141947) = [(49725, 2), (49726, 2), (49727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum308 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum309 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum310 ∈ Elkies28.K28C248.rawData := by simp [Elkies28.K28C248.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z002.datum308 (mem248 Elkies28.K28Z002.datum308 hm0) ⟨49725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum309 (mem248 Elkies28.K28Z002.datum309 hm1) ⟨49726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z002.datum310 (mem248 Elkies28.K28Z002.datum310 hm2) ⟨49727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141947

def part000 : List (Fin 149155) := [rowFin 141848, rowFin 141849, rowFin 141850, rowFin 141851, rowFin 141852, rowFin 141853, rowFin 141854, rowFin 141855, rowFin 141856, rowFin 141857]

def part001 : List (Fin 149155) := [rowFin 141858, rowFin 141859, rowFin 141860, rowFin 141861, rowFin 141862, rowFin 141863, rowFin 141864, rowFin 141865, rowFin 141866, rowFin 141867]

def part002 : List (Fin 149155) := [rowFin 141868, rowFin 141869, rowFin 141870, rowFin 141871, rowFin 141872, rowFin 141873, rowFin 141874, rowFin 141875, rowFin 141876, rowFin 141877]

def part003 : List (Fin 149155) := [rowFin 141878, rowFin 141879, rowFin 141880, rowFin 141881, rowFin 141882, rowFin 141883, rowFin 141884, rowFin 141885, rowFin 141886, rowFin 141887]

def part004 : List (Fin 149155) := [rowFin 141888, rowFin 141889, rowFin 141890, rowFin 141891, rowFin 141892, rowFin 141893, rowFin 141894, rowFin 141895, rowFin 141896, rowFin 141897]

def part005 : List (Fin 149155) := [rowFin 141898, rowFin 141899, rowFin 141900, rowFin 141901, rowFin 141902, rowFin 141903, rowFin 141904, rowFin 141905, rowFin 141906, rowFin 141907]

def part006 : List (Fin 149155) := [rowFin 141908, rowFin 141909, rowFin 141910, rowFin 141911, rowFin 141912, rowFin 141913, rowFin 141914, rowFin 141915, rowFin 141916, rowFin 141917]

def part007 : List (Fin 149155) := [rowFin 141918, rowFin 141919, rowFin 141920, rowFin 141921, rowFin 141922, rowFin 141923, rowFin 141924, rowFin 141925, rowFin 141926, rowFin 141927]

def part008 : List (Fin 149155) := [rowFin 141928, rowFin 141929, rowFin 141930, rowFin 141931, rowFin 141932, rowFin 141933, rowFin 141934, rowFin 141935, rowFin 141936, rowFin 141937]

def part009 : List (Fin 149155) := [rowFin 141938, rowFin 141939, rowFin 141940, rowFin 141941, rowFin 141942, rowFin 141943, rowFin 141944, rowFin 141945, rowFin 141946, rowFin 141947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141848.done (And.intro Row141849.done (And.intro Row141850.done (And.intro Row141851.done (And.intro Row141852.done (And.intro Row141853.done (And.intro Row141854.done (And.intro Row141855.done (And.intro Row141856.done (Row141857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141858.done (And.intro Row141859.done (And.intro Row141860.done (And.intro Row141861.done (And.intro Row141862.done (And.intro Row141863.done (And.intro Row141864.done (And.intro Row141865.done (And.intro Row141866.done (Row141867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141868.done (And.intro Row141869.done (And.intro Row141870.done (And.intro Row141871.done (And.intro Row141872.done (And.intro Row141873.done (And.intro Row141874.done (And.intro Row141875.done (And.intro Row141876.done (Row141877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141878.done (And.intro Row141879.done (And.intro Row141880.done (And.intro Row141881.done (And.intro Row141882.done (And.intro Row141883.done (And.intro Row141884.done (And.intro Row141885.done (And.intro Row141886.done (Row141887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141888.done (And.intro Row141889.done (And.intro Row141890.done (And.intro Row141891.done (And.intro Row141892.done (And.intro Row141893.done (And.intro Row141894.done (And.intro Row141895.done (And.intro Row141896.done (Row141897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141898.done (And.intro Row141899.done (And.intro Row141900.done (And.intro Row141901.done (And.intro Row141902.done (And.intro Row141903.done (And.intro Row141904.done (And.intro Row141905.done (And.intro Row141906.done (Row141907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141908.done (And.intro Row141909.done (And.intro Row141910.done (And.intro Row141911.done (And.intro Row141912.done (And.intro Row141913.done (And.intro Row141914.done (And.intro Row141915.done (And.intro Row141916.done (Row141917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141918.done (And.intro Row141919.done (And.intro Row141920.done (And.intro Row141921.done (And.intro Row141922.done (And.intro Row141923.done (And.intro Row141924.done (And.intro Row141925.done (And.intro Row141926.done (Row141927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141928.done (And.intro Row141929.done (And.intro Row141930.done (And.intro Row141931.done (And.intro Row141932.done (And.intro Row141933.done (And.intro Row141934.done (And.intro Row141935.done (And.intro Row141936.done (Row141937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141938.done (And.intro Row141939.done (And.intro Row141940.done (And.intro Row141941.done (And.intro Row141942.done (And.intro Row141943.done (And.intro Row141944.done (And.intro Row141945.done (And.intro Row141946.done (Row141947.done)))))))))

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
end Elkies28.ScalarShards.G083
