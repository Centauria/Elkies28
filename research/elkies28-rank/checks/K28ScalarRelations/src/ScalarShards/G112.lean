import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z019

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G112
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem333 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C333.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem334 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C334.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem335 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C335.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N041.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))

namespace Row144748
local instance : Fact (Nat.Prime 838769) := ⟨Elkies28.K28Z019.datum207.prime⟩
noncomputable def split : SplitData 838769 where
  t0 := Elkies28.K28Z019.datum207.translatedRoot
  t1 := Elkies28.K28Z019.datum208.translatedRoot
  t2 := Elkies28.K28Z019.datum209.translatedRoot
  exponent := Elkies28.K28Z019.datum207.exponent
  root0 := Elkies28.K28Z019.datum207.root
  root1 := Elkies28.K28Z019.datum208.root
  root2 := Elkies28.K28Z019.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66624, by decide⟩ ⟨66625, by decide⟩ ⟨66626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144748) = [(66624, 2), (66625, 2), (66626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum207 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum208 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum209 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum207 (mem333 Elkies28.K28Z019.datum207 hm0) ⟨66624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum208 (mem333 Elkies28.K28Z019.datum208 hm1) ⟨66625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum209 (mem333 Elkies28.K28Z019.datum209 hm2) ⟨66626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144748

namespace Row144749
local instance : Fact (Nat.Prime 838807) := ⟨Elkies28.K28Z019.datum212.prime⟩
noncomputable def split : SplitData 838807 where
  t0 := Elkies28.K28Z019.datum212.translatedRoot
  t1 := Elkies28.K28Z019.datum213.translatedRoot
  t2 := Elkies28.K28Z019.datum214.translatedRoot
  exponent := Elkies28.K28Z019.datum212.exponent
  root0 := Elkies28.K28Z019.datum212.root
  root1 := Elkies28.K28Z019.datum213.root
  root2 := Elkies28.K28Z019.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66629, by decide⟩ ⟨66630, by decide⟩ ⟨66631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144749) = [(66629, 2), (66630, 2), (66631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum212 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum213 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum214 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum212 (mem333 Elkies28.K28Z019.datum212 hm0) ⟨66629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum213 (mem333 Elkies28.K28Z019.datum213 hm1) ⟨66630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum214 (mem333 Elkies28.K28Z019.datum214 hm2) ⟨66631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144749

namespace Row144750
local instance : Fact (Nat.Prime 838837) := ⟨Elkies28.K28Z019.datum216.prime⟩
noncomputable def split : SplitData 838837 where
  t0 := Elkies28.K28Z019.datum216.translatedRoot
  t1 := Elkies28.K28Z019.datum217.translatedRoot
  t2 := Elkies28.K28Z019.datum218.translatedRoot
  exponent := Elkies28.K28Z019.datum216.exponent
  root0 := Elkies28.K28Z019.datum216.root
  root1 := Elkies28.K28Z019.datum217.root
  root2 := Elkies28.K28Z019.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66633, by decide⟩ ⟨66634, by decide⟩ ⟨66635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144750) = [(66633, 2), (66634, 2), (66635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum216 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum217 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum218 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum216 (mem333 Elkies28.K28Z019.datum216 hm0) ⟨66633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum217 (mem333 Elkies28.K28Z019.datum217 hm1) ⟨66634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum218 (mem333 Elkies28.K28Z019.datum218 hm2) ⟨66635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144750

namespace Row144751
local instance : Fact (Nat.Prime 838919) := ⟨Elkies28.K28Z019.datum222.prime⟩
noncomputable def split : SplitData 838919 where
  t0 := Elkies28.K28Z019.datum222.translatedRoot
  t1 := Elkies28.K28Z019.datum223.translatedRoot
  t2 := Elkies28.K28Z019.datum224.translatedRoot
  exponent := Elkies28.K28Z019.datum222.exponent
  root0 := Elkies28.K28Z019.datum222.root
  root1 := Elkies28.K28Z019.datum223.root
  root2 := Elkies28.K28Z019.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66639, by decide⟩ ⟨66640, by decide⟩ ⟨66641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144751) = [(66639, 2), (66640, 2), (66641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum222 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum223 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum224 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum222 (mem333 Elkies28.K28Z019.datum222 hm0) ⟨66639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum223 (mem333 Elkies28.K28Z019.datum223 hm1) ⟨66640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum224 (mem333 Elkies28.K28Z019.datum224 hm2) ⟨66641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144751

namespace Row144752
local instance : Fact (Nat.Prime 838931) := ⟨Elkies28.K28Z019.datum226.prime⟩
noncomputable def split : SplitData 838931 where
  t0 := Elkies28.K28Z019.datum226.translatedRoot
  t1 := Elkies28.K28Z019.datum227.translatedRoot
  t2 := Elkies28.K28Z019.datum228.translatedRoot
  exponent := Elkies28.K28Z019.datum226.exponent
  root0 := Elkies28.K28Z019.datum226.root
  root1 := Elkies28.K28Z019.datum227.root
  root2 := Elkies28.K28Z019.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66643, by decide⟩ ⟨66644, by decide⟩ ⟨66645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144752) = [(66643, 2), (66644, 2), (66645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum226 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum227 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum228 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum226 (mem333 Elkies28.K28Z019.datum226 hm0) ⟨66643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum227 (mem333 Elkies28.K28Z019.datum227 hm1) ⟨66644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum228 (mem333 Elkies28.K28Z019.datum228 hm2) ⟨66645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144752

namespace Row144753
local instance : Fact (Nat.Prime 838969) := ⟨Elkies28.K28Z019.datum233.prime⟩
noncomputable def split : SplitData 838969 where
  t0 := Elkies28.K28Z019.datum233.translatedRoot
  t1 := Elkies28.K28Z019.datum234.translatedRoot
  t2 := Elkies28.K28Z019.datum235.translatedRoot
  exponent := Elkies28.K28Z019.datum233.exponent
  root0 := Elkies28.K28Z019.datum233.root
  root1 := Elkies28.K28Z019.datum234.root
  root2 := Elkies28.K28Z019.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66650, by decide⟩ ⟨66651, by decide⟩ ⟨66652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144753) = [(66650, 2), (66651, 2), (66652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum233 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum234 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum235 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum233 (mem333 Elkies28.K28Z019.datum233 hm0) ⟨66650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum234 (mem333 Elkies28.K28Z019.datum234 hm1) ⟨66651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum235 (mem333 Elkies28.K28Z019.datum235 hm2) ⟨66652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144753

namespace Row144754
local instance : Fact (Nat.Prime 839087) := ⟨Elkies28.K28Z019.datum238.prime⟩
noncomputable def split : SplitData 839087 where
  t0 := Elkies28.K28Z019.datum238.translatedRoot
  t1 := Elkies28.K28Z019.datum239.translatedRoot
  t2 := Elkies28.K28Z019.datum240.translatedRoot
  exponent := Elkies28.K28Z019.datum238.exponent
  root0 := Elkies28.K28Z019.datum238.root
  root1 := Elkies28.K28Z019.datum239.root
  root2 := Elkies28.K28Z019.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66655, by decide⟩ ⟨66656, by decide⟩ ⟨66657, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144754) = [(66655, 2), (66656, 2), (66657, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum238 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum239 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum240 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum238 (mem333 Elkies28.K28Z019.datum238 hm0) ⟨66655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum239 (mem333 Elkies28.K28Z019.datum239 hm1) ⟨66656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum240 (mem333 Elkies28.K28Z019.datum240 hm2) ⟨66657, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144754

namespace Row144755
local instance : Fact (Nat.Prime 839131) := ⟨Elkies28.K28Z019.datum241.prime⟩
noncomputable def split : SplitData 839131 where
  t0 := Elkies28.K28Z019.datum241.translatedRoot
  t1 := Elkies28.K28Z019.datum242.translatedRoot
  t2 := Elkies28.K28Z019.datum243.translatedRoot
  exponent := Elkies28.K28Z019.datum241.exponent
  root0 := Elkies28.K28Z019.datum241.root
  root1 := Elkies28.K28Z019.datum242.root
  root2 := Elkies28.K28Z019.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66658, by decide⟩ ⟨66659, by decide⟩ ⟨66660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144755) = [(66658, 2), (66659, 2), (66660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum241 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum242 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum243 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum241 (mem333 Elkies28.K28Z019.datum241 hm0) ⟨66658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum242 (mem333 Elkies28.K28Z019.datum242 hm1) ⟨66659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum243 (mem333 Elkies28.K28Z019.datum243 hm2) ⟨66660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144755

namespace Row144756
local instance : Fact (Nat.Prime 839227) := ⟨Elkies28.K28Z019.datum245.prime⟩
noncomputable def split : SplitData 839227 where
  t0 := Elkies28.K28Z019.datum245.translatedRoot
  t1 := Elkies28.K28Z019.datum246.translatedRoot
  t2 := Elkies28.K28Z019.datum247.translatedRoot
  exponent := Elkies28.K28Z019.datum245.exponent
  root0 := Elkies28.K28Z019.datum245.root
  root1 := Elkies28.K28Z019.datum246.root
  root2 := Elkies28.K28Z019.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66662, by decide⟩ ⟨66663, by decide⟩ ⟨66664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144756) = [(66662, 2), (66663, 2), (66664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum245 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum246 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum247 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum245 (mem333 Elkies28.K28Z019.datum245 hm0) ⟨66662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum246 (mem333 Elkies28.K28Z019.datum246 hm1) ⟨66663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum247 (mem333 Elkies28.K28Z019.datum247 hm2) ⟨66664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144756

namespace Row144757
local instance : Fact (Nat.Prime 839269) := ⟨Elkies28.K28Z019.datum249.prime⟩
noncomputable def split : SplitData 839269 where
  t0 := Elkies28.K28Z019.datum249.translatedRoot
  t1 := Elkies28.K28Z019.datum250.translatedRoot
  t2 := Elkies28.K28Z019.datum251.translatedRoot
  exponent := Elkies28.K28Z019.datum249.exponent
  root0 := Elkies28.K28Z019.datum249.root
  root1 := Elkies28.K28Z019.datum250.root
  root2 := Elkies28.K28Z019.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66666, by decide⟩ ⟨66667, by decide⟩ ⟨66668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144757) = [(66666, 2), (66667, 2), (66668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum249 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum250 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum251 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum249 (mem333 Elkies28.K28Z019.datum249 hm0) ⟨66666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum250 (mem333 Elkies28.K28Z019.datum250 hm1) ⟨66667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum251 (mem333 Elkies28.K28Z019.datum251 hm2) ⟨66668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144757

namespace Row144758
local instance : Fact (Nat.Prime 839381) := ⟨Elkies28.K28Z019.datum255.prime⟩
noncomputable def split : SplitData 839381 where
  t0 := Elkies28.K28Z019.datum255.translatedRoot
  t1 := Elkies28.K28Z019.datum256.translatedRoot
  t2 := Elkies28.K28Z019.datum257.translatedRoot
  exponent := Elkies28.K28Z019.datum255.exponent
  root0 := Elkies28.K28Z019.datum255.root
  root1 := Elkies28.K28Z019.datum256.root
  root2 := Elkies28.K28Z019.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66672, by decide⟩ ⟨66673, by decide⟩ ⟨66674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144758) = [(66672, 2), (66673, 2), (66674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum255 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum256 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum257 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum255 (mem333 Elkies28.K28Z019.datum255 hm0) ⟨66672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum256 (mem333 Elkies28.K28Z019.datum256 hm1) ⟨66673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum257 (mem333 Elkies28.K28Z019.datum257 hm2) ⟨66674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144758

namespace Row144759
local instance : Fact (Nat.Prime 839413) := ⟨Elkies28.K28Z019.datum258.prime⟩
noncomputable def split : SplitData 839413 where
  t0 := Elkies28.K28Z019.datum258.translatedRoot
  t1 := Elkies28.K28Z019.datum259.translatedRoot
  t2 := Elkies28.K28Z019.datum260.translatedRoot
  exponent := Elkies28.K28Z019.datum258.exponent
  root0 := Elkies28.K28Z019.datum258.root
  root1 := Elkies28.K28Z019.datum259.root
  root2 := Elkies28.K28Z019.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66675, by decide⟩ ⟨66676, by decide⟩ ⟨66677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144759) = [(66675, 2), (66676, 2), (66677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum258 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum259 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum260 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum258 (mem333 Elkies28.K28Z019.datum258 hm0) ⟨66675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum259 (mem333 Elkies28.K28Z019.datum259 hm1) ⟨66676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum260 (mem333 Elkies28.K28Z019.datum260 hm2) ⟨66677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144759

namespace Row144760
local instance : Fact (Nat.Prime 839491) := ⟨Elkies28.K28Z019.datum266.prime⟩
noncomputable def split : SplitData 839491 where
  t0 := Elkies28.K28Z019.datum266.translatedRoot
  t1 := Elkies28.K28Z019.datum267.translatedRoot
  t2 := Elkies28.K28Z019.datum268.translatedRoot
  exponent := Elkies28.K28Z019.datum266.exponent
  root0 := Elkies28.K28Z019.datum266.root
  root1 := Elkies28.K28Z019.datum267.root
  root2 := Elkies28.K28Z019.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66683, by decide⟩ ⟨66684, by decide⟩ ⟨66685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144760) = [(66683, 2), (66684, 2), (66685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum266 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum267 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum268 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum266 (mem333 Elkies28.K28Z019.datum266 hm0) ⟨66683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum267 (mem333 Elkies28.K28Z019.datum267 hm1) ⟨66684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum268 (mem333 Elkies28.K28Z019.datum268 hm2) ⟨66685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144760

namespace Row144761
local instance : Fact (Nat.Prime 839563) := ⟨Elkies28.K28Z019.datum272.prime⟩
noncomputable def split : SplitData 839563 where
  t0 := Elkies28.K28Z019.datum272.translatedRoot
  t1 := Elkies28.K28Z019.datum273.translatedRoot
  t2 := Elkies28.K28Z019.datum274.translatedRoot
  exponent := Elkies28.K28Z019.datum272.exponent
  root0 := Elkies28.K28Z019.datum272.root
  root1 := Elkies28.K28Z019.datum273.root
  root2 := Elkies28.K28Z019.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66689, by decide⟩ ⟨66690, by decide⟩ ⟨66691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144761) = [(66689, 2), (66690, 2), (66691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum272 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum273 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum274 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum272 (mem333 Elkies28.K28Z019.datum272 hm0) ⟨66689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum273 (mem333 Elkies28.K28Z019.datum273 hm1) ⟨66690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum274 (mem333 Elkies28.K28Z019.datum274 hm2) ⟨66691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144761

namespace Row144762
local instance : Fact (Nat.Prime 839603) := ⟨Elkies28.K28Z019.datum276.prime⟩
noncomputable def split : SplitData 839603 where
  t0 := Elkies28.K28Z019.datum276.translatedRoot
  t1 := Elkies28.K28Z019.datum277.translatedRoot
  t2 := Elkies28.K28Z019.datum278.translatedRoot
  exponent := Elkies28.K28Z019.datum276.exponent
  root0 := Elkies28.K28Z019.datum276.root
  root1 := Elkies28.K28Z019.datum277.root
  root2 := Elkies28.K28Z019.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66693, by decide⟩ ⟨66694, by decide⟩ ⟨66695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144762) = [(66693, 2), (66694, 2), (66695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum276 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum277 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum278 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum276 (mem333 Elkies28.K28Z019.datum276 hm0) ⟨66693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum277 (mem333 Elkies28.K28Z019.datum277 hm1) ⟨66694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum278 (mem333 Elkies28.K28Z019.datum278 hm2) ⟨66695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144762

namespace Row144763
local instance : Fact (Nat.Prime 839617) := ⟨Elkies28.K28Z019.datum280.prime⟩
noncomputable def split : SplitData 839617 where
  t0 := Elkies28.K28Z019.datum280.translatedRoot
  t1 := Elkies28.K28Z019.datum281.translatedRoot
  t2 := Elkies28.K28Z019.datum282.translatedRoot
  exponent := Elkies28.K28Z019.datum280.exponent
  root0 := Elkies28.K28Z019.datum280.root
  root1 := Elkies28.K28Z019.datum281.root
  root2 := Elkies28.K28Z019.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66697, by decide⟩ ⟨66698, by decide⟩ ⟨66699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144763) = [(66697, 2), (66698, 2), (66699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum280 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum281 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum282 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum280 (mem333 Elkies28.K28Z019.datum280 hm0) ⟨66697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum281 (mem333 Elkies28.K28Z019.datum281 hm1) ⟨66698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum282 (mem333 Elkies28.K28Z019.datum282 hm2) ⟨66699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144763

namespace Row144764
local instance : Fact (Nat.Prime 839621) := ⟨Elkies28.K28Z019.datum283.prime⟩
noncomputable def split : SplitData 839621 where
  t0 := Elkies28.K28Z019.datum283.translatedRoot
  t1 := Elkies28.K28Z019.datum284.translatedRoot
  t2 := Elkies28.K28Z019.datum285.translatedRoot
  exponent := Elkies28.K28Z019.datum283.exponent
  root0 := Elkies28.K28Z019.datum283.root
  root1 := Elkies28.K28Z019.datum284.root
  root2 := Elkies28.K28Z019.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66700, by decide⟩ ⟨66701, by decide⟩ ⟨66702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144764) = [(66700, 2), (66701, 2), (66702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum283 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum284 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum285 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum283 (mem333 Elkies28.K28Z019.datum283 hm0) ⟨66700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum284 (mem333 Elkies28.K28Z019.datum284 hm1) ⟨66701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum285 (mem333 Elkies28.K28Z019.datum285 hm2) ⟨66702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144764

namespace Row144765
local instance : Fact (Nat.Prime 839767) := ⟨Elkies28.K28Z019.datum291.prime⟩
noncomputable def split : SplitData 839767 where
  t0 := Elkies28.K28Z019.datum291.translatedRoot
  t1 := Elkies28.K28Z019.datum292.translatedRoot
  t2 := Elkies28.K28Z019.datum293.translatedRoot
  exponent := Elkies28.K28Z019.datum291.exponent
  root0 := Elkies28.K28Z019.datum291.root
  root1 := Elkies28.K28Z019.datum292.root
  root2 := Elkies28.K28Z019.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66708, by decide⟩ ⟨66709, by decide⟩ ⟨66710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144765) = [(66708, 2), (66709, 2), (66710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum291 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum292 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum293 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum291 (mem333 Elkies28.K28Z019.datum291 hm0) ⟨66708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum292 (mem333 Elkies28.K28Z019.datum292 hm1) ⟨66709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum293 (mem333 Elkies28.K28Z019.datum293 hm2) ⟨66710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144765

namespace Row144766
local instance : Fact (Nat.Prime 839903) := ⟨Elkies28.K28Z019.datum301.prime⟩
noncomputable def split : SplitData 839903 where
  t0 := Elkies28.K28Z019.datum301.translatedRoot
  t1 := Elkies28.K28Z019.datum302.translatedRoot
  t2 := Elkies28.K28Z019.datum303.translatedRoot
  exponent := Elkies28.K28Z019.datum301.exponent
  root0 := Elkies28.K28Z019.datum301.root
  root1 := Elkies28.K28Z019.datum302.root
  root2 := Elkies28.K28Z019.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66718, by decide⟩ ⟨66719, by decide⟩ ⟨66720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144766) = [(66718, 2), (66719, 2), (66720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum301 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum302 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum303 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum301 (mem333 Elkies28.K28Z019.datum301 hm0) ⟨66718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum302 (mem333 Elkies28.K28Z019.datum302 hm1) ⟨66719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum303 (mem333 Elkies28.K28Z019.datum303 hm2) ⟨66720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144766

namespace Row144767
local instance : Fact (Nat.Prime 839921) := ⟨Elkies28.K28Z019.datum304.prime⟩
noncomputable def split : SplitData 839921 where
  t0 := Elkies28.K28Z019.datum304.translatedRoot
  t1 := Elkies28.K28Z019.datum305.translatedRoot
  t2 := Elkies28.K28Z019.datum306.translatedRoot
  exponent := Elkies28.K28Z019.datum304.exponent
  root0 := Elkies28.K28Z019.datum304.root
  root1 := Elkies28.K28Z019.datum305.root
  root2 := Elkies28.K28Z019.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66721, by decide⟩ ⟨66722, by decide⟩ ⟨66723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144767) = [(66721, 2), (66722, 2), (66723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum304 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum305 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum306 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum304 (mem333 Elkies28.K28Z019.datum304 hm0) ⟨66721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum305 (mem333 Elkies28.K28Z019.datum305 hm1) ⟨66722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum306 (mem333 Elkies28.K28Z019.datum306 hm2) ⟨66723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144767

namespace Row144768
local instance : Fact (Nat.Prime 840023) := ⟨Elkies28.K28Z019.datum309.prime⟩
noncomputable def split : SplitData 840023 where
  t0 := Elkies28.K28Z019.datum309.translatedRoot
  t1 := Elkies28.K28Z019.datum310.translatedRoot
  t2 := Elkies28.K28Z019.datum311.translatedRoot
  exponent := Elkies28.K28Z019.datum309.exponent
  root0 := Elkies28.K28Z019.datum309.root
  root1 := Elkies28.K28Z019.datum310.root
  root2 := Elkies28.K28Z019.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66726, by decide⟩ ⟨66727, by decide⟩ ⟨66728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144768) = [(66726, 2), (66727, 2), (66728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum309 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum310 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum311 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum309 (mem333 Elkies28.K28Z019.datum309 hm0) ⟨66726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum310 (mem333 Elkies28.K28Z019.datum310 hm1) ⟨66727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum311 (mem333 Elkies28.K28Z019.datum311 hm2) ⟨66728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144768

namespace Row144769
local instance : Fact (Nat.Prime 840053) := ⟨Elkies28.K28Z019.datum312.prime⟩
noncomputable def split : SplitData 840053 where
  t0 := Elkies28.K28Z019.datum312.translatedRoot
  t1 := Elkies28.K28Z019.datum313.translatedRoot
  t2 := Elkies28.K28Z019.datum314.translatedRoot
  exponent := Elkies28.K28Z019.datum312.exponent
  root0 := Elkies28.K28Z019.datum312.root
  root1 := Elkies28.K28Z019.datum313.root
  root2 := Elkies28.K28Z019.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66729, by decide⟩ ⟨66730, by decide⟩ ⟨66731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144769) = [(66729, 2), (66730, 2), (66731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum312 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum313 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum314 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum312 (mem333 Elkies28.K28Z019.datum312 hm0) ⟨66729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum313 (mem333 Elkies28.K28Z019.datum313 hm1) ⟨66730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum314 (mem333 Elkies28.K28Z019.datum314 hm2) ⟨66731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144769

namespace Row144770
local instance : Fact (Nat.Prime 840223) := ⟨Elkies28.K28Z019.datum321.prime⟩
noncomputable def split : SplitData 840223 where
  t0 := Elkies28.K28Z019.datum321.translatedRoot
  t1 := Elkies28.K28Z019.datum322.translatedRoot
  t2 := Elkies28.K28Z019.datum323.translatedRoot
  exponent := Elkies28.K28Z019.datum321.exponent
  root0 := Elkies28.K28Z019.datum321.root
  root1 := Elkies28.K28Z019.datum322.root
  root2 := Elkies28.K28Z019.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66738, by decide⟩ ⟨66739, by decide⟩ ⟨66740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144770) = [(66738, 2), (66739, 2), (66740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum321 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum322 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum323 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum321 (mem333 Elkies28.K28Z019.datum321 hm0) ⟨66738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum322 (mem333 Elkies28.K28Z019.datum322 hm1) ⟨66739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum323 (mem333 Elkies28.K28Z019.datum323 hm2) ⟨66740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144770

namespace Row144771
local instance : Fact (Nat.Prime 840253) := ⟨Elkies28.K28Z019.datum325.prime⟩
noncomputable def split : SplitData 840253 where
  t0 := Elkies28.K28Z019.datum325.translatedRoot
  t1 := Elkies28.K28Z019.datum326.translatedRoot
  t2 := Elkies28.K28Z019.datum327.translatedRoot
  exponent := Elkies28.K28Z019.datum325.exponent
  root0 := Elkies28.K28Z019.datum325.root
  root1 := Elkies28.K28Z019.datum326.root
  root2 := Elkies28.K28Z019.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66742, by decide⟩ ⟨66743, by decide⟩ ⟨66744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144771) = [(66742, 2), (66743, 2), (66744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum325 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum326 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum327 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum325 (mem333 Elkies28.K28Z019.datum325 hm0) ⟨66742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum326 (mem333 Elkies28.K28Z019.datum326 hm1) ⟨66743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum327 (mem333 Elkies28.K28Z019.datum327 hm2) ⟨66744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144771

namespace Row144772
local instance : Fact (Nat.Prime 840269) := ⟨Elkies28.K28Z019.datum328.prime⟩
noncomputable def split : SplitData 840269 where
  t0 := Elkies28.K28Z019.datum328.translatedRoot
  t1 := Elkies28.K28Z019.datum329.translatedRoot
  t2 := Elkies28.K28Z019.datum330.translatedRoot
  exponent := Elkies28.K28Z019.datum328.exponent
  root0 := Elkies28.K28Z019.datum328.root
  root1 := Elkies28.K28Z019.datum329.root
  root2 := Elkies28.K28Z019.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66745, by decide⟩ ⟨66746, by decide⟩ ⟨66747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144772) = [(66745, 2), (66746, 2), (66747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum328 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum329 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum330 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum328 (mem333 Elkies28.K28Z019.datum328 hm0) ⟨66745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum329 (mem333 Elkies28.K28Z019.datum329 hm1) ⟨66746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum330 (mem333 Elkies28.K28Z019.datum330 hm2) ⟨66747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144772

namespace Row144773
local instance : Fact (Nat.Prime 840277) := ⟨Elkies28.K28Z019.datum331.prime⟩
noncomputable def split : SplitData 840277 where
  t0 := Elkies28.K28Z019.datum331.translatedRoot
  t1 := Elkies28.K28Z019.datum332.translatedRoot
  t2 := Elkies28.K28Z019.datum333.translatedRoot
  exponent := Elkies28.K28Z019.datum331.exponent
  root0 := Elkies28.K28Z019.datum331.root
  root1 := Elkies28.K28Z019.datum332.root
  root2 := Elkies28.K28Z019.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66748, by decide⟩ ⟨66749, by decide⟩ ⟨66750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144773) = [(66748, 2), (66749, 2), (66750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum331 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum332 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum333 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum331 (mem333 Elkies28.K28Z019.datum331 hm0) ⟨66748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum332 (mem333 Elkies28.K28Z019.datum332 hm1) ⟨66749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum333 (mem333 Elkies28.K28Z019.datum333 hm2) ⟨66750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144773

namespace Row144774
local instance : Fact (Nat.Prime 840451) := ⟨Elkies28.K28Z019.datum340.prime⟩
noncomputable def split : SplitData 840451 where
  t0 := Elkies28.K28Z019.datum340.translatedRoot
  t1 := Elkies28.K28Z019.datum341.translatedRoot
  t2 := Elkies28.K28Z019.datum342.translatedRoot
  exponent := Elkies28.K28Z019.datum340.exponent
  root0 := Elkies28.K28Z019.datum340.root
  root1 := Elkies28.K28Z019.datum341.root
  root2 := Elkies28.K28Z019.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66757, by decide⟩ ⟨66758, by decide⟩ ⟨66759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144774) = [(66757, 2), (66758, 2), (66759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum340 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum341 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum342 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum340 (mem333 Elkies28.K28Z019.datum340 hm0) ⟨66757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum341 (mem333 Elkies28.K28Z019.datum341 hm1) ⟨66758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum342 (mem333 Elkies28.K28Z019.datum342 hm2) ⟨66759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144774

namespace Row144775
local instance : Fact (Nat.Prime 840523) := ⟨Elkies28.K28Z019.datum347.prime⟩
noncomputable def split : SplitData 840523 where
  t0 := Elkies28.K28Z019.datum347.translatedRoot
  t1 := Elkies28.K28Z019.datum348.translatedRoot
  t2 := Elkies28.K28Z019.datum349.translatedRoot
  exponent := Elkies28.K28Z019.datum347.exponent
  root0 := Elkies28.K28Z019.datum347.root
  root1 := Elkies28.K28Z019.datum348.root
  root2 := Elkies28.K28Z019.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66764, by decide⟩ ⟨66765, by decide⟩ ⟨66766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144775) = [(66764, 2), (66765, 2), (66766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum347 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum348 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum349 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum347 (mem333 Elkies28.K28Z019.datum347 hm0) ⟨66764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum348 (mem333 Elkies28.K28Z019.datum348 hm1) ⟨66765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum349 (mem333 Elkies28.K28Z019.datum349 hm2) ⟨66766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144775

namespace Row144776
local instance : Fact (Nat.Prime 840571) := ⟨Elkies28.K28Z019.datum351.prime⟩
noncomputable def split : SplitData 840571 where
  t0 := Elkies28.K28Z019.datum351.translatedRoot
  t1 := Elkies28.K28Z019.datum352.translatedRoot
  t2 := Elkies28.K28Z019.datum353.translatedRoot
  exponent := Elkies28.K28Z019.datum351.exponent
  root0 := Elkies28.K28Z019.datum351.root
  root1 := Elkies28.K28Z019.datum352.root
  root2 := Elkies28.K28Z019.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66768, by decide⟩ ⟨66769, by decide⟩ ⟨66770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144776) = [(66768, 2), (66769, 2), (66770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum351 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum352 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum353 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum351 (mem333 Elkies28.K28Z019.datum351 hm0) ⟨66768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum352 (mem333 Elkies28.K28Z019.datum352 hm1) ⟨66769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum353 (mem333 Elkies28.K28Z019.datum353 hm2) ⟨66770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144776

namespace Row144777
local instance : Fact (Nat.Prime 840661) := ⟨Elkies28.K28Z019.datum356.prime⟩
noncomputable def split : SplitData 840661 where
  t0 := Elkies28.K28Z019.datum356.translatedRoot
  t1 := Elkies28.K28Z019.datum357.translatedRoot
  t2 := Elkies28.K28Z019.datum358.translatedRoot
  exponent := Elkies28.K28Z019.datum356.exponent
  root0 := Elkies28.K28Z019.datum356.root
  root1 := Elkies28.K28Z019.datum357.root
  root2 := Elkies28.K28Z019.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66773, by decide⟩ ⟨66774, by decide⟩ ⟨66775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144777) = [(66773, 2), (66774, 2), (66775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum356 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum357 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum358 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum356 (mem333 Elkies28.K28Z019.datum356 hm0) ⟨66773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum357 (mem333 Elkies28.K28Z019.datum357 hm1) ⟨66774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum358 (mem333 Elkies28.K28Z019.datum358 hm2) ⟨66775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144777

namespace Row144778
local instance : Fact (Nat.Prime 840761) := ⟨Elkies28.K28Z019.datum363.prime⟩
noncomputable def split : SplitData 840761 where
  t0 := Elkies28.K28Z019.datum363.translatedRoot
  t1 := Elkies28.K28Z019.datum364.translatedRoot
  t2 := Elkies28.K28Z019.datum365.translatedRoot
  exponent := Elkies28.K28Z019.datum363.exponent
  root0 := Elkies28.K28Z019.datum363.root
  root1 := Elkies28.K28Z019.datum364.root
  root2 := Elkies28.K28Z019.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66780, by decide⟩ ⟨66781, by decide⟩ ⟨66782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144778) = [(66780, 2), (66781, 2), (66782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum363 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum364 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum365 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum363 (mem333 Elkies28.K28Z019.datum363 hm0) ⟨66780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum364 (mem333 Elkies28.K28Z019.datum364 hm1) ⟨66781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum365 (mem333 Elkies28.K28Z019.datum365 hm2) ⟨66782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144778

namespace Row144779
local instance : Fact (Nat.Prime 840907) := ⟨Elkies28.K28Z019.datum371.prime⟩
noncomputable def split : SplitData 840907 where
  t0 := Elkies28.K28Z019.datum371.translatedRoot
  t1 := Elkies28.K28Z019.datum372.translatedRoot
  t2 := Elkies28.K28Z019.datum373.translatedRoot
  exponent := Elkies28.K28Z019.datum371.exponent
  root0 := Elkies28.K28Z019.datum371.root
  root1 := Elkies28.K28Z019.datum372.root
  root2 := Elkies28.K28Z019.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66788, by decide⟩ ⟨66789, by decide⟩ ⟨66790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144779) = [(66788, 2), (66789, 2), (66790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum371 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum372 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum373 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum371 (mem333 Elkies28.K28Z019.datum371 hm0) ⟨66788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum372 (mem333 Elkies28.K28Z019.datum372 hm1) ⟨66789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum373 (mem333 Elkies28.K28Z019.datum373 hm2) ⟨66790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144779

namespace Row144780
local instance : Fact (Nat.Prime 840989) := ⟨Elkies28.K28Z019.datum379.prime⟩
noncomputable def split : SplitData 840989 where
  t0 := Elkies28.K28Z019.datum379.translatedRoot
  t1 := Elkies28.K28Z019.datum380.translatedRoot
  t2 := Elkies28.K28Z019.datum381.translatedRoot
  exponent := Elkies28.K28Z019.datum379.exponent
  root0 := Elkies28.K28Z019.datum379.root
  root1 := Elkies28.K28Z019.datum380.root
  root2 := Elkies28.K28Z019.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66796, by decide⟩ ⟨66797, by decide⟩ ⟨66798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144780) = [(66796, 2), (66797, 2), (66798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum379 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum380 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum381 ∈ Elkies28.K28C333.rawData := by simp [Elkies28.K28C333.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum379 (mem333 Elkies28.K28Z019.datum379 hm0) ⟨66796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum380 (mem333 Elkies28.K28Z019.datum380 hm1) ⟨66797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum381 (mem333 Elkies28.K28Z019.datum381 hm2) ⟨66798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144780

namespace Row144781
local instance : Fact (Nat.Prime 841081) := ⟨Elkies28.K28Z019.datum388.prime⟩
noncomputable def split : SplitData 841081 where
  t0 := Elkies28.K28Z019.datum388.translatedRoot
  t1 := Elkies28.K28Z019.datum389.translatedRoot
  t2 := Elkies28.K28Z019.datum390.translatedRoot
  exponent := Elkies28.K28Z019.datum388.exponent
  root0 := Elkies28.K28Z019.datum388.root
  root1 := Elkies28.K28Z019.datum389.root
  root2 := Elkies28.K28Z019.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66805, by decide⟩ ⟨66806, by decide⟩ ⟨66807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144781) = [(66805, 2), (66806, 2), (66807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum388 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum389 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum390 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum388 (mem334 Elkies28.K28Z019.datum388 hm0) ⟨66805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum389 (mem334 Elkies28.K28Z019.datum389 hm1) ⟨66806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum390 (mem334 Elkies28.K28Z019.datum390 hm2) ⟨66807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144781

namespace Row144782
local instance : Fact (Nat.Prime 841147) := ⟨Elkies28.K28Z019.datum394.prime⟩
noncomputable def split : SplitData 841147 where
  t0 := Elkies28.K28Z019.datum394.translatedRoot
  t1 := Elkies28.K28Z019.datum395.translatedRoot
  t2 := Elkies28.K28Z019.datum396.translatedRoot
  exponent := Elkies28.K28Z019.datum394.exponent
  root0 := Elkies28.K28Z019.datum394.root
  root1 := Elkies28.K28Z019.datum395.root
  root2 := Elkies28.K28Z019.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66811, by decide⟩ ⟨66812, by decide⟩ ⟨66813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144782) = [(66811, 2), (66812, 2), (66813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum394 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum395 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum396 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum394 (mem334 Elkies28.K28Z019.datum394 hm0) ⟨66811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum395 (mem334 Elkies28.K28Z019.datum395 hm1) ⟨66812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum396 (mem334 Elkies28.K28Z019.datum396 hm2) ⟨66813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144782

namespace Row144783
local instance : Fact (Nat.Prime 841207) := ⟨Elkies28.K28Z019.datum398.prime⟩
noncomputable def split : SplitData 841207 where
  t0 := Elkies28.K28Z019.datum398.translatedRoot
  t1 := Elkies28.K28Z019.datum399.translatedRoot
  t2 := Elkies28.K28Z019.datum400.translatedRoot
  exponent := Elkies28.K28Z019.datum398.exponent
  root0 := Elkies28.K28Z019.datum398.root
  root1 := Elkies28.K28Z019.datum399.root
  root2 := Elkies28.K28Z019.datum400.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66815, by decide⟩ ⟨66816, by decide⟩ ⟨66817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144783) = [(66815, 2), (66816, 2), (66817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum398 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum399 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum400 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum398 (mem334 Elkies28.K28Z019.datum398 hm0) ⟨66815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum399 (mem334 Elkies28.K28Z019.datum399 hm1) ⟨66816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum400 (mem334 Elkies28.K28Z019.datum400 hm2) ⟨66817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144783

namespace Row144784
local instance : Fact (Nat.Prime 841307) := ⟨Elkies28.K28Z019.datum407.prime⟩
noncomputable def split : SplitData 841307 where
  t0 := Elkies28.K28Z019.datum407.translatedRoot
  t1 := Elkies28.K28Z019.datum408.translatedRoot
  t2 := Elkies28.K28Z019.datum409.translatedRoot
  exponent := Elkies28.K28Z019.datum407.exponent
  root0 := Elkies28.K28Z019.datum407.root
  root1 := Elkies28.K28Z019.datum408.root
  root2 := Elkies28.K28Z019.datum409.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66824, by decide⟩ ⟨66825, by decide⟩ ⟨66826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144784) = [(66824, 2), (66825, 2), (66826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum407 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum408 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum409 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum407 (mem334 Elkies28.K28Z019.datum407 hm0) ⟨66824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum408 (mem334 Elkies28.K28Z019.datum408 hm1) ⟨66825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum409 (mem334 Elkies28.K28Z019.datum409 hm2) ⟨66826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144784

namespace Row144785
local instance : Fact (Nat.Prime 841327) := ⟨Elkies28.K28Z019.datum410.prime⟩
noncomputable def split : SplitData 841327 where
  t0 := Elkies28.K28Z019.datum410.translatedRoot
  t1 := Elkies28.K28Z019.datum411.translatedRoot
  t2 := Elkies28.K28Z019.datum412.translatedRoot
  exponent := Elkies28.K28Z019.datum410.exponent
  root0 := Elkies28.K28Z019.datum410.root
  root1 := Elkies28.K28Z019.datum411.root
  root2 := Elkies28.K28Z019.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66827, by decide⟩ ⟨66828, by decide⟩ ⟨66829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144785) = [(66827, 2), (66828, 2), (66829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum410 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum411 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum412 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum410 (mem334 Elkies28.K28Z019.datum410 hm0) ⟨66827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum411 (mem334 Elkies28.K28Z019.datum411 hm1) ⟨66828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum412 (mem334 Elkies28.K28Z019.datum412 hm2) ⟨66829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144785

namespace Row144786
local instance : Fact (Nat.Prime 841663) := ⟨Elkies28.K28Z019.datum422.prime⟩
noncomputable def split : SplitData 841663 where
  t0 := Elkies28.K28Z019.datum422.translatedRoot
  t1 := Elkies28.K28Z019.datum423.translatedRoot
  t2 := Elkies28.K28Z019.datum424.translatedRoot
  exponent := Elkies28.K28Z019.datum422.exponent
  root0 := Elkies28.K28Z019.datum422.root
  root1 := Elkies28.K28Z019.datum423.root
  root2 := Elkies28.K28Z019.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66839, by decide⟩ ⟨66840, by decide⟩ ⟨66841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144786) = [(66839, 2), (66840, 2), (66841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum422 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum423 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum424 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum422 (mem334 Elkies28.K28Z019.datum422 hm0) ⟨66839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum423 (mem334 Elkies28.K28Z019.datum423 hm1) ⟨66840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum424 (mem334 Elkies28.K28Z019.datum424 hm2) ⟨66841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144786

namespace Row144787
local instance : Fact (Nat.Prime 841727) := ⟨Elkies28.K28Z019.datum427.prime⟩
noncomputable def split : SplitData 841727 where
  t0 := Elkies28.K28Z019.datum427.translatedRoot
  t1 := Elkies28.K28Z019.datum428.translatedRoot
  t2 := Elkies28.K28Z019.datum429.translatedRoot
  exponent := Elkies28.K28Z019.datum427.exponent
  root0 := Elkies28.K28Z019.datum427.root
  root1 := Elkies28.K28Z019.datum428.root
  root2 := Elkies28.K28Z019.datum429.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66844, by decide⟩ ⟨66845, by decide⟩ ⟨66846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144787) = [(66844, 2), (66845, 2), (66846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum427 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum428 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum429 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum427 (mem334 Elkies28.K28Z019.datum427 hm0) ⟨66844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum428 (mem334 Elkies28.K28Z019.datum428 hm1) ⟨66845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum429 (mem334 Elkies28.K28Z019.datum429 hm2) ⟨66846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144787

namespace Row144788
local instance : Fact (Nat.Prime 841751) := ⟨Elkies28.K28Z019.datum431.prime⟩
noncomputable def split : SplitData 841751 where
  t0 := Elkies28.K28Z019.datum431.translatedRoot
  t1 := Elkies28.K28Z019.datum432.translatedRoot
  t2 := Elkies28.K28Z019.datum433.translatedRoot
  exponent := Elkies28.K28Z019.datum431.exponent
  root0 := Elkies28.K28Z019.datum431.root
  root1 := Elkies28.K28Z019.datum432.root
  root2 := Elkies28.K28Z019.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66848, by decide⟩ ⟨66849, by decide⟩ ⟨66850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144788) = [(66848, 2), (66849, 2), (66850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum431 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum432 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum433 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum431 (mem334 Elkies28.K28Z019.datum431 hm0) ⟨66848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum432 (mem334 Elkies28.K28Z019.datum432 hm1) ⟨66849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum433 (mem334 Elkies28.K28Z019.datum433 hm2) ⟨66850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144788

namespace Row144789
local instance : Fact (Nat.Prime 841801) := ⟨Elkies28.K28Z019.datum434.prime⟩
noncomputable def split : SplitData 841801 where
  t0 := Elkies28.K28Z019.datum434.translatedRoot
  t1 := Elkies28.K28Z019.datum435.translatedRoot
  t2 := Elkies28.K28Z019.datum436.translatedRoot
  exponent := Elkies28.K28Z019.datum434.exponent
  root0 := Elkies28.K28Z019.datum434.root
  root1 := Elkies28.K28Z019.datum435.root
  root2 := Elkies28.K28Z019.datum436.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66851, by decide⟩ ⟨66852, by decide⟩ ⟨66853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144789) = [(66851, 2), (66852, 2), (66853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum434 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum435 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum436 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum434 (mem334 Elkies28.K28Z019.datum434 hm0) ⟨66851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum435 (mem334 Elkies28.K28Z019.datum435 hm1) ⟨66852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum436 (mem334 Elkies28.K28Z019.datum436 hm2) ⟨66853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144789

namespace Row144790
local instance : Fact (Nat.Prime 841873) := ⟨Elkies28.K28Z019.datum439.prime⟩
noncomputable def split : SplitData 841873 where
  t0 := Elkies28.K28Z019.datum439.translatedRoot
  t1 := Elkies28.K28Z019.datum440.translatedRoot
  t2 := Elkies28.K28Z019.datum441.translatedRoot
  exponent := Elkies28.K28Z019.datum439.exponent
  root0 := Elkies28.K28Z019.datum439.root
  root1 := Elkies28.K28Z019.datum440.root
  root2 := Elkies28.K28Z019.datum441.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66856, by decide⟩ ⟨66857, by decide⟩ ⟨66858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144790) = [(66856, 2), (66857, 2), (66858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum439 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum440 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum441 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum439 (mem334 Elkies28.K28Z019.datum439 hm0) ⟨66856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum440 (mem334 Elkies28.K28Z019.datum440 hm1) ⟨66857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum441 (mem334 Elkies28.K28Z019.datum441 hm2) ⟨66858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144790

namespace Row144791
local instance : Fact (Nat.Prime 841987) := ⟨Elkies28.K28Z019.datum446.prime⟩
noncomputable def split : SplitData 841987 where
  t0 := Elkies28.K28Z019.datum446.translatedRoot
  t1 := Elkies28.K28Z019.datum447.translatedRoot
  t2 := Elkies28.K28Z019.datum448.translatedRoot
  exponent := Elkies28.K28Z019.datum446.exponent
  root0 := Elkies28.K28Z019.datum446.root
  root1 := Elkies28.K28Z019.datum447.root
  root2 := Elkies28.K28Z019.datum448.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66863, by decide⟩ ⟨66864, by decide⟩ ⟨66865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144791) = [(66863, 2), (66864, 2), (66865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum446 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum447 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum448 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum446 (mem334 Elkies28.K28Z019.datum446 hm0) ⟨66863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum447 (mem334 Elkies28.K28Z019.datum447 hm1) ⟨66864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum448 (mem334 Elkies28.K28Z019.datum448 hm2) ⟨66865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144791

namespace Row144792
local instance : Fact (Nat.Prime 842041) := ⟨Elkies28.K28Z019.datum450.prime⟩
noncomputable def split : SplitData 842041 where
  t0 := Elkies28.K28Z019.datum450.translatedRoot
  t1 := Elkies28.K28Z019.datum451.translatedRoot
  t2 := Elkies28.K28Z019.datum452.translatedRoot
  exponent := Elkies28.K28Z019.datum450.exponent
  root0 := Elkies28.K28Z019.datum450.root
  root1 := Elkies28.K28Z019.datum451.root
  root2 := Elkies28.K28Z019.datum452.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66867, by decide⟩ ⟨66868, by decide⟩ ⟨66869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144792) = [(66867, 2), (66868, 2), (66869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum450 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum451 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum452 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum450 (mem334 Elkies28.K28Z019.datum450 hm0) ⟨66867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum451 (mem334 Elkies28.K28Z019.datum451 hm1) ⟨66868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum452 (mem334 Elkies28.K28Z019.datum452 hm2) ⟨66869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144792

namespace Row144793
local instance : Fact (Nat.Prime 842081) := ⟨Elkies28.K28Z019.datum457.prime⟩
noncomputable def split : SplitData 842081 where
  t0 := Elkies28.K28Z019.datum457.translatedRoot
  t1 := Elkies28.K28Z019.datum458.translatedRoot
  t2 := Elkies28.K28Z019.datum459.translatedRoot
  exponent := Elkies28.K28Z019.datum457.exponent
  root0 := Elkies28.K28Z019.datum457.root
  root1 := Elkies28.K28Z019.datum458.root
  root2 := Elkies28.K28Z019.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66874, by decide⟩ ⟨66875, by decide⟩ ⟨66876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144793) = [(66874, 2), (66875, 2), (66876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum457 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum458 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum459 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum457 (mem334 Elkies28.K28Z019.datum457 hm0) ⟨66874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum458 (mem334 Elkies28.K28Z019.datum458 hm1) ⟨66875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum459 (mem334 Elkies28.K28Z019.datum459 hm2) ⟨66876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144793

namespace Row144794
local instance : Fact (Nat.Prime 842089) := ⟨Elkies28.K28Z019.datum461.prime⟩
noncomputable def split : SplitData 842089 where
  t0 := Elkies28.K28Z019.datum461.translatedRoot
  t1 := Elkies28.K28Z019.datum462.translatedRoot
  t2 := Elkies28.K28Z019.datum463.translatedRoot
  exponent := Elkies28.K28Z019.datum461.exponent
  root0 := Elkies28.K28Z019.datum461.root
  root1 := Elkies28.K28Z019.datum462.root
  root2 := Elkies28.K28Z019.datum463.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66878, by decide⟩ ⟨66879, by decide⟩ ⟨66880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144794) = [(66878, 2), (66879, 2), (66880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum461 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum462 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum463 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum461 (mem334 Elkies28.K28Z019.datum461 hm0) ⟨66878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum462 (mem334 Elkies28.K28Z019.datum462 hm1) ⟨66879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum463 (mem334 Elkies28.K28Z019.datum463 hm2) ⟨66880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144794

namespace Row144795
local instance : Fact (Nat.Prime 842167) := ⟨Elkies28.K28Z019.datum469.prime⟩
noncomputable def split : SplitData 842167 where
  t0 := Elkies28.K28Z019.datum469.translatedRoot
  t1 := Elkies28.K28Z019.datum470.translatedRoot
  t2 := Elkies28.K28Z019.datum471.translatedRoot
  exponent := Elkies28.K28Z019.datum469.exponent
  root0 := Elkies28.K28Z019.datum469.root
  root1 := Elkies28.K28Z019.datum470.root
  root2 := Elkies28.K28Z019.datum471.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66886, by decide⟩ ⟨66887, by decide⟩ ⟨66888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144795) = [(66886, 2), (66887, 2), (66888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum469 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum470 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum471 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum469 (mem334 Elkies28.K28Z019.datum469 hm0) ⟨66886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum470 (mem334 Elkies28.K28Z019.datum470 hm1) ⟨66887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum471 (mem334 Elkies28.K28Z019.datum471 hm2) ⟨66888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144795

namespace Row144796
local instance : Fact (Nat.Prime 842209) := ⟨Elkies28.K28Z019.datum473.prime⟩
noncomputable def split : SplitData 842209 where
  t0 := Elkies28.K28Z019.datum473.translatedRoot
  t1 := Elkies28.K28Z019.datum474.translatedRoot
  t2 := Elkies28.K28Z019.datum475.translatedRoot
  exponent := Elkies28.K28Z019.datum473.exponent
  root0 := Elkies28.K28Z019.datum473.root
  root1 := Elkies28.K28Z019.datum474.root
  root2 := Elkies28.K28Z019.datum475.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66890, by decide⟩ ⟨66891, by decide⟩ ⟨66892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144796) = [(66890, 2), (66891, 2), (66892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum473 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum474 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum475 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum473 (mem334 Elkies28.K28Z019.datum473 hm0) ⟨66890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum474 (mem334 Elkies28.K28Z019.datum474 hm1) ⟨66891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum475 (mem334 Elkies28.K28Z019.datum475 hm2) ⟨66892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144796

namespace Row144797
local instance : Fact (Nat.Prime 842249) := ⟨Elkies28.K28Z019.datum476.prime⟩
noncomputable def split : SplitData 842249 where
  t0 := Elkies28.K28Z019.datum476.translatedRoot
  t1 := Elkies28.K28Z019.datum477.translatedRoot
  t2 := Elkies28.K28Z019.datum478.translatedRoot
  exponent := Elkies28.K28Z019.datum476.exponent
  root0 := Elkies28.K28Z019.datum476.root
  root1 := Elkies28.K28Z019.datum477.root
  root2 := Elkies28.K28Z019.datum478.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66893, by decide⟩ ⟨66894, by decide⟩ ⟨66895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144797) = [(66893, 2), (66894, 2), (66895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum476 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum477 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum478 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum476 (mem334 Elkies28.K28Z019.datum476 hm0) ⟨66893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum477 (mem334 Elkies28.K28Z019.datum477 hm1) ⟨66894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum478 (mem334 Elkies28.K28Z019.datum478 hm2) ⟨66895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144797

namespace Row144798
local instance : Fact (Nat.Prime 842267) := ⟨Elkies28.K28Z019.datum479.prime⟩
noncomputable def split : SplitData 842267 where
  t0 := Elkies28.K28Z019.datum479.translatedRoot
  t1 := Elkies28.K28Z019.datum480.translatedRoot
  t2 := Elkies28.K28Z019.datum481.translatedRoot
  exponent := Elkies28.K28Z019.datum479.exponent
  root0 := Elkies28.K28Z019.datum479.root
  root1 := Elkies28.K28Z019.datum480.root
  root2 := Elkies28.K28Z019.datum481.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66896, by decide⟩ ⟨66897, by decide⟩ ⟨66898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144798) = [(66896, 2), (66897, 2), (66898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum479 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum480 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum481 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum479 (mem334 Elkies28.K28Z019.datum479 hm0) ⟨66896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum480 (mem334 Elkies28.K28Z019.datum480 hm1) ⟨66897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum481 (mem334 Elkies28.K28Z019.datum481 hm2) ⟨66898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144798

namespace Row144799
local instance : Fact (Nat.Prime 842339) := ⟨Elkies28.K28Z019.datum486.prime⟩
noncomputable def split : SplitData 842339 where
  t0 := Elkies28.K28Z019.datum486.translatedRoot
  t1 := Elkies28.K28Z019.datum487.translatedRoot
  t2 := Elkies28.K28Z019.datum488.translatedRoot
  exponent := Elkies28.K28Z019.datum486.exponent
  root0 := Elkies28.K28Z019.datum486.root
  root1 := Elkies28.K28Z019.datum487.root
  root2 := Elkies28.K28Z019.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66903, by decide⟩ ⟨66904, by decide⟩ ⟨66905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144799) = [(66903, 2), (66904, 2), (66905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum486 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum487 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum488 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum486 (mem334 Elkies28.K28Z019.datum486 hm0) ⟨66903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum487 (mem334 Elkies28.K28Z019.datum487 hm1) ⟨66904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum488 (mem334 Elkies28.K28Z019.datum488 hm2) ⟨66905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144799

namespace Row144800
local instance : Fact (Nat.Prime 842371) := ⟨Elkies28.K28Z019.datum491.prime⟩
noncomputable def split : SplitData 842371 where
  t0 := Elkies28.K28Z019.datum491.translatedRoot
  t1 := Elkies28.K28Z019.datum492.translatedRoot
  t2 := Elkies28.K28Z019.datum493.translatedRoot
  exponent := Elkies28.K28Z019.datum491.exponent
  root0 := Elkies28.K28Z019.datum491.root
  root1 := Elkies28.K28Z019.datum492.root
  root2 := Elkies28.K28Z019.datum493.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66908, by decide⟩ ⟨66909, by decide⟩ ⟨66910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144800) = [(66908, 2), (66909, 2), (66910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum491 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum492 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum493 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum491 (mem334 Elkies28.K28Z019.datum491 hm0) ⟨66908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum492 (mem334 Elkies28.K28Z019.datum492 hm1) ⟨66909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum493 (mem334 Elkies28.K28Z019.datum493 hm2) ⟨66910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144800

namespace Row144801
local instance : Fact (Nat.Prime 842393) := ⟨Elkies28.K28Z019.datum494.prime⟩
noncomputable def split : SplitData 842393 where
  t0 := Elkies28.K28Z019.datum494.translatedRoot
  t1 := Elkies28.K28Z019.datum495.translatedRoot
  t2 := Elkies28.K28Z019.datum496.translatedRoot
  exponent := Elkies28.K28Z019.datum494.exponent
  root0 := Elkies28.K28Z019.datum494.root
  root1 := Elkies28.K28Z019.datum495.root
  root2 := Elkies28.K28Z019.datum496.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66911, by decide⟩ ⟨66912, by decide⟩ ⟨66913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144801) = [(66911, 2), (66912, 2), (66913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum494 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum495 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum496 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum494 (mem334 Elkies28.K28Z019.datum494 hm0) ⟨66911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum495 (mem334 Elkies28.K28Z019.datum495 hm1) ⟨66912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum496 (mem334 Elkies28.K28Z019.datum496 hm2) ⟨66913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144801

namespace Row144802
local instance : Fact (Nat.Prime 842423) := ⟨Elkies28.K28Z019.datum499.prime⟩
noncomputable def split : SplitData 842423 where
  t0 := Elkies28.K28Z019.datum499.translatedRoot
  t1 := Elkies28.K28Z019.datum500.translatedRoot
  t2 := Elkies28.K28Z019.datum501.translatedRoot
  exponent := Elkies28.K28Z019.datum499.exponent
  root0 := Elkies28.K28Z019.datum499.root
  root1 := Elkies28.K28Z019.datum500.root
  root2 := Elkies28.K28Z019.datum501.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66916, by decide⟩ ⟨66917, by decide⟩ ⟨66918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144802) = [(66916, 2), (66917, 2), (66918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum499 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum500 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum501 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum499 (mem334 Elkies28.K28Z019.datum499 hm0) ⟨66916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum500 (mem334 Elkies28.K28Z019.datum500 hm1) ⟨66917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum501 (mem334 Elkies28.K28Z019.datum501 hm2) ⟨66918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144802

namespace Row144803
local instance : Fact (Nat.Prime 842449) := ⟨Elkies28.K28Z019.datum503.prime⟩
noncomputable def split : SplitData 842449 where
  t0 := Elkies28.K28Z019.datum503.translatedRoot
  t1 := Elkies28.K28Z019.datum504.translatedRoot
  t2 := Elkies28.K28Z019.datum505.translatedRoot
  exponent := Elkies28.K28Z019.datum503.exponent
  root0 := Elkies28.K28Z019.datum503.root
  root1 := Elkies28.K28Z019.datum504.root
  root2 := Elkies28.K28Z019.datum505.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66920, by decide⟩ ⟨66921, by decide⟩ ⟨66922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144803) = [(66920, 2), (66921, 2), (66922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum503 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum504 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum505 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum503 (mem334 Elkies28.K28Z019.datum503 hm0) ⟨66920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum504 (mem334 Elkies28.K28Z019.datum504 hm1) ⟨66921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum505 (mem334 Elkies28.K28Z019.datum505 hm2) ⟨66922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144803

namespace Row144804
local instance : Fact (Nat.Prime 842771) := ⟨Elkies28.K28Z019.datum520.prime⟩
noncomputable def split : SplitData 842771 where
  t0 := Elkies28.K28Z019.datum520.translatedRoot
  t1 := Elkies28.K28Z019.datum521.translatedRoot
  t2 := Elkies28.K28Z019.datum522.translatedRoot
  exponent := Elkies28.K28Z019.datum520.exponent
  root0 := Elkies28.K28Z019.datum520.root
  root1 := Elkies28.K28Z019.datum521.root
  root2 := Elkies28.K28Z019.datum522.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66937, by decide⟩ ⟨66938, by decide⟩ ⟨66939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144804) = [(66937, 2), (66938, 2), (66939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum520 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum521 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum522 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum520 (mem334 Elkies28.K28Z019.datum520 hm0) ⟨66937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum521 (mem334 Elkies28.K28Z019.datum521 hm1) ⟨66938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum522 (mem334 Elkies28.K28Z019.datum522 hm2) ⟨66939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144804

namespace Row144805
local instance : Fact (Nat.Prime 842869) := ⟨Elkies28.K28Z019.datum527.prime⟩
noncomputable def split : SplitData 842869 where
  t0 := Elkies28.K28Z019.datum527.translatedRoot
  t1 := Elkies28.K28Z019.datum528.translatedRoot
  t2 := Elkies28.K28Z019.datum529.translatedRoot
  exponent := Elkies28.K28Z019.datum527.exponent
  root0 := Elkies28.K28Z019.datum527.root
  root1 := Elkies28.K28Z019.datum528.root
  root2 := Elkies28.K28Z019.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66944, by decide⟩ ⟨66945, by decide⟩ ⟨66946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144805) = [(66944, 2), (66945, 2), (66946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum527 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum528 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum529 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum527 (mem334 Elkies28.K28Z019.datum527 hm0) ⟨66944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum528 (mem334 Elkies28.K28Z019.datum528 hm1) ⟨66945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum529 (mem334 Elkies28.K28Z019.datum529 hm2) ⟨66946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144805

namespace Row144806
local instance : Fact (Nat.Prime 842957) := ⟨Elkies28.K28Z019.datum533.prime⟩
noncomputable def split : SplitData 842957 where
  t0 := Elkies28.K28Z019.datum533.translatedRoot
  t1 := Elkies28.K28Z019.datum534.translatedRoot
  t2 := Elkies28.K28Z019.datum535.translatedRoot
  exponent := Elkies28.K28Z019.datum533.exponent
  root0 := Elkies28.K28Z019.datum533.root
  root1 := Elkies28.K28Z019.datum534.root
  root2 := Elkies28.K28Z019.datum535.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66950, by decide⟩ ⟨66951, by decide⟩ ⟨66952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144806) = [(66950, 2), (66951, 2), (66952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum533 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum534 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum535 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum533 (mem334 Elkies28.K28Z019.datum533 hm0) ⟨66950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum534 (mem334 Elkies28.K28Z019.datum534 hm1) ⟨66951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum535 (mem334 Elkies28.K28Z019.datum535 hm2) ⟨66952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144806

namespace Row144807
local instance : Fact (Nat.Prime 842977) := ⟨Elkies28.K28Z019.datum537.prime⟩
noncomputable def split : SplitData 842977 where
  t0 := Elkies28.K28Z019.datum537.translatedRoot
  t1 := Elkies28.K28Z019.datum538.translatedRoot
  t2 := Elkies28.K28Z019.datum539.translatedRoot
  exponent := Elkies28.K28Z019.datum537.exponent
  root0 := Elkies28.K28Z019.datum537.root
  root1 := Elkies28.K28Z019.datum538.root
  root2 := Elkies28.K28Z019.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66954, by decide⟩ ⟨66955, by decide⟩ ⟨66956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144807) = [(66954, 2), (66955, 2), (66956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum537 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum538 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum539 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum537 (mem334 Elkies28.K28Z019.datum537 hm0) ⟨66954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum538 (mem334 Elkies28.K28Z019.datum538 hm1) ⟨66955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum539 (mem334 Elkies28.K28Z019.datum539 hm2) ⟨66956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144807

namespace Row144808
local instance : Fact (Nat.Prime 842987) := ⟨Elkies28.K28Z019.datum541.prime⟩
noncomputable def split : SplitData 842987 where
  t0 := Elkies28.K28Z019.datum541.translatedRoot
  t1 := Elkies28.K28Z019.datum542.translatedRoot
  t2 := Elkies28.K28Z019.datum543.translatedRoot
  exponent := Elkies28.K28Z019.datum541.exponent
  root0 := Elkies28.K28Z019.datum541.root
  root1 := Elkies28.K28Z019.datum542.root
  root2 := Elkies28.K28Z019.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66958, by decide⟩ ⟨66959, by decide⟩ ⟨66960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144808) = [(66958, 2), (66959, 2), (66960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum541 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum542 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum543 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum541 (mem334 Elkies28.K28Z019.datum541 hm0) ⟨66958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum542 (mem334 Elkies28.K28Z019.datum542 hm1) ⟨66959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum543 (mem334 Elkies28.K28Z019.datum543 hm2) ⟨66960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144808

namespace Row144809
local instance : Fact (Nat.Prime 842993) := ⟨Elkies28.K28Z019.datum544.prime⟩
noncomputable def split : SplitData 842993 where
  t0 := Elkies28.K28Z019.datum544.translatedRoot
  t1 := Elkies28.K28Z019.datum545.translatedRoot
  t2 := Elkies28.K28Z019.datum546.translatedRoot
  exponent := Elkies28.K28Z019.datum544.exponent
  root0 := Elkies28.K28Z019.datum544.root
  root1 := Elkies28.K28Z019.datum545.root
  root2 := Elkies28.K28Z019.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66961, by decide⟩ ⟨66962, by decide⟩ ⟨66963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144809) = [(66961, 2), (66962, 2), (66963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum544 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum545 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum546 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum544 (mem334 Elkies28.K28Z019.datum544 hm0) ⟨66961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum545 (mem334 Elkies28.K28Z019.datum545 hm1) ⟨66962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum546 (mem334 Elkies28.K28Z019.datum546 hm2) ⟨66963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144809

namespace Row144810
local instance : Fact (Nat.Prime 843131) := ⟨Elkies28.K28Z019.datum550.prime⟩
noncomputable def split : SplitData 843131 where
  t0 := Elkies28.K28Z019.datum550.translatedRoot
  t1 := Elkies28.K28Z019.datum551.translatedRoot
  t2 := Elkies28.K28Z019.datum552.translatedRoot
  exponent := Elkies28.K28Z019.datum550.exponent
  root0 := Elkies28.K28Z019.datum550.root
  root1 := Elkies28.K28Z019.datum551.root
  root2 := Elkies28.K28Z019.datum552.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66967, by decide⟩ ⟨66968, by decide⟩ ⟨66969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144810) = [(66967, 2), (66968, 2), (66969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum550 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum551 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum552 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum550 (mem334 Elkies28.K28Z019.datum550 hm0) ⟨66967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum551 (mem334 Elkies28.K28Z019.datum551 hm1) ⟨66968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum552 (mem334 Elkies28.K28Z019.datum552 hm2) ⟨66969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144810

namespace Row144811
local instance : Fact (Nat.Prime 843137) := ⟨Elkies28.K28Z019.datum553.prime⟩
noncomputable def split : SplitData 843137 where
  t0 := Elkies28.K28Z019.datum553.translatedRoot
  t1 := Elkies28.K28Z019.datum554.translatedRoot
  t2 := Elkies28.K28Z019.datum555.translatedRoot
  exponent := Elkies28.K28Z019.datum553.exponent
  root0 := Elkies28.K28Z019.datum553.root
  root1 := Elkies28.K28Z019.datum554.root
  root2 := Elkies28.K28Z019.datum555.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66970, by decide⟩ ⟨66971, by decide⟩ ⟨66972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144811) = [(66970, 2), (66971, 2), (66972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum553 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum554 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum555 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum553 (mem334 Elkies28.K28Z019.datum553 hm0) ⟨66970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum554 (mem334 Elkies28.K28Z019.datum554 hm1) ⟨66971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum555 (mem334 Elkies28.K28Z019.datum555 hm2) ⟨66972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144811

namespace Row144812
local instance : Fact (Nat.Prime 843307) := ⟨Elkies28.K28Z019.datum561.prime⟩
noncomputable def split : SplitData 843307 where
  t0 := Elkies28.K28Z019.datum561.translatedRoot
  t1 := Elkies28.K28Z019.datum562.translatedRoot
  t2 := Elkies28.K28Z019.datum563.translatedRoot
  exponent := Elkies28.K28Z019.datum561.exponent
  root0 := Elkies28.K28Z019.datum561.root
  root1 := Elkies28.K28Z019.datum562.root
  root2 := Elkies28.K28Z019.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66978, by decide⟩ ⟨66979, by decide⟩ ⟨66980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144812) = [(66978, 2), (66979, 2), (66980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum561 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum562 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum563 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum561 (mem334 Elkies28.K28Z019.datum561 hm0) ⟨66978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum562 (mem334 Elkies28.K28Z019.datum562 hm1) ⟨66979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum563 (mem334 Elkies28.K28Z019.datum563 hm2) ⟨66980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144812

namespace Row144813
local instance : Fact (Nat.Prime 843371) := ⟨Elkies28.K28Z019.datum566.prime⟩
noncomputable def split : SplitData 843371 where
  t0 := Elkies28.K28Z019.datum566.translatedRoot
  t1 := Elkies28.K28Z019.datum567.translatedRoot
  t2 := Elkies28.K28Z019.datum568.translatedRoot
  exponent := Elkies28.K28Z019.datum566.exponent
  root0 := Elkies28.K28Z019.datum566.root
  root1 := Elkies28.K28Z019.datum567.root
  root2 := Elkies28.K28Z019.datum568.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66983, by decide⟩ ⟨66984, by decide⟩ ⟨66985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144813) = [(66983, 2), (66984, 2), (66985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum566 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum567 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum568 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum566 (mem334 Elkies28.K28Z019.datum566 hm0) ⟨66983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum567 (mem334 Elkies28.K28Z019.datum567 hm1) ⟨66984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum568 (mem334 Elkies28.K28Z019.datum568 hm2) ⟨66985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144813

namespace Row144814
local instance : Fact (Nat.Prime 843503) := ⟨Elkies28.K28Z019.datum576.prime⟩
noncomputable def split : SplitData 843503 where
  t0 := Elkies28.K28Z019.datum576.translatedRoot
  t1 := Elkies28.K28Z019.datum577.translatedRoot
  t2 := Elkies28.K28Z019.datum578.translatedRoot
  exponent := Elkies28.K28Z019.datum576.exponent
  root0 := Elkies28.K28Z019.datum576.root
  root1 := Elkies28.K28Z019.datum577.root
  root2 := Elkies28.K28Z019.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66993, by decide⟩ ⟨66994, by decide⟩ ⟨66995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144814) = [(66993, 2), (66994, 2), (66995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum576 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum577 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum578 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum576 (mem334 Elkies28.K28Z019.datum576 hm0) ⟨66993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum577 (mem334 Elkies28.K28Z019.datum577 hm1) ⟨66994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum578 (mem334 Elkies28.K28Z019.datum578 hm2) ⟨66995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144814

namespace Row144815
local instance : Fact (Nat.Prime 843559) := ⟨Elkies28.K28Z019.datum582.prime⟩
noncomputable def split : SplitData 843559 where
  t0 := Elkies28.K28Z019.datum582.translatedRoot
  t1 := Elkies28.K28Z019.datum583.translatedRoot
  t2 := Elkies28.K28Z019.datum584.translatedRoot
  exponent := Elkies28.K28Z019.datum582.exponent
  root0 := Elkies28.K28Z019.datum582.root
  root1 := Elkies28.K28Z019.datum583.root
  root2 := Elkies28.K28Z019.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨66999, by decide⟩ ⟨67000, by decide⟩ ⟨67001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144815) = [(66999, 2), (67000, 2), (67001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum582 ∈ Elkies28.K28C334.rawData := by simp [Elkies28.K28C334.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum583 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum584 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum582 (mem334 Elkies28.K28Z019.datum582 hm0) ⟨66999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum583 (mem335 Elkies28.K28Z019.datum583 hm1) ⟨67000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum584 (mem335 Elkies28.K28Z019.datum584 hm2) ⟨67001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144815

namespace Row144816
local instance : Fact (Nat.Prime 843629) := ⟨Elkies28.K28Z019.datum587.prime⟩
noncomputable def split : SplitData 843629 where
  t0 := Elkies28.K28Z019.datum587.translatedRoot
  t1 := Elkies28.K28Z019.datum588.translatedRoot
  t2 := Elkies28.K28Z019.datum589.translatedRoot
  exponent := Elkies28.K28Z019.datum587.exponent
  root0 := Elkies28.K28Z019.datum587.root
  root1 := Elkies28.K28Z019.datum588.root
  root2 := Elkies28.K28Z019.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67004, by decide⟩ ⟨67005, by decide⟩ ⟨67006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144816) = [(67004, 2), (67005, 2), (67006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum587 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum588 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum589 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum587 (mem335 Elkies28.K28Z019.datum587 hm0) ⟨67004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum588 (mem335 Elkies28.K28Z019.datum588 hm1) ⟨67005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum589 (mem335 Elkies28.K28Z019.datum589 hm2) ⟨67006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144816

namespace Row144817
local instance : Fact (Nat.Prime 843757) := ⟨Elkies28.K28Z019.datum592.prime⟩
noncomputable def split : SplitData 843757 where
  t0 := Elkies28.K28Z019.datum592.translatedRoot
  t1 := Elkies28.K28Z019.datum593.translatedRoot
  t2 := Elkies28.K28Z019.datum594.translatedRoot
  exponent := Elkies28.K28Z019.datum592.exponent
  root0 := Elkies28.K28Z019.datum592.root
  root1 := Elkies28.K28Z019.datum593.root
  root2 := Elkies28.K28Z019.datum594.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67009, by decide⟩ ⟨67010, by decide⟩ ⟨67011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144817) = [(67009, 2), (67010, 2), (67011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum592 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum593 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum594 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum592 (mem335 Elkies28.K28Z019.datum592 hm0) ⟨67009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum593 (mem335 Elkies28.K28Z019.datum593 hm1) ⟨67010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum594 (mem335 Elkies28.K28Z019.datum594 hm2) ⟨67011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144817

namespace Row144818
local instance : Fact (Nat.Prime 843793) := ⟨Elkies28.K28Z019.datum598.prime⟩
noncomputable def split : SplitData 843793 where
  t0 := Elkies28.K28Z019.datum598.translatedRoot
  t1 := Elkies28.K28Z019.datum599.translatedRoot
  t2 := Elkies28.K28Z019.datum600.translatedRoot
  exponent := Elkies28.K28Z019.datum598.exponent
  root0 := Elkies28.K28Z019.datum598.root
  root1 := Elkies28.K28Z019.datum599.root
  root2 := Elkies28.K28Z019.datum600.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67015, by decide⟩ ⟨67016, by decide⟩ ⟨67017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144818) = [(67015, 2), (67016, 2), (67017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum598 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum599 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum600 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum598 (mem335 Elkies28.K28Z019.datum598 hm0) ⟨67015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum599 (mem335 Elkies28.K28Z019.datum599 hm1) ⟨67016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum600 (mem335 Elkies28.K28Z019.datum600 hm2) ⟨67017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144818

namespace Row144819
local instance : Fact (Nat.Prime 843883) := ⟨Elkies28.K28Z019.datum604.prime⟩
noncomputable def split : SplitData 843883 where
  t0 := Elkies28.K28Z019.datum604.translatedRoot
  t1 := Elkies28.K28Z019.datum605.translatedRoot
  t2 := Elkies28.K28Z019.datum606.translatedRoot
  exponent := Elkies28.K28Z019.datum604.exponent
  root0 := Elkies28.K28Z019.datum604.root
  root1 := Elkies28.K28Z019.datum605.root
  root2 := Elkies28.K28Z019.datum606.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67021, by decide⟩ ⟨67022, by decide⟩ ⟨67023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144819) = [(67021, 2), (67022, 2), (67023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum604 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum605 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum606 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum604 (mem335 Elkies28.K28Z019.datum604 hm0) ⟨67021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum605 (mem335 Elkies28.K28Z019.datum605 hm1) ⟨67022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum606 (mem335 Elkies28.K28Z019.datum606 hm2) ⟨67023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144819

namespace Row144820
local instance : Fact (Nat.Prime 843889) := ⟨Elkies28.K28Z019.datum607.prime⟩
noncomputable def split : SplitData 843889 where
  t0 := Elkies28.K28Z019.datum607.translatedRoot
  t1 := Elkies28.K28Z019.datum608.translatedRoot
  t2 := Elkies28.K28Z019.datum609.translatedRoot
  exponent := Elkies28.K28Z019.datum607.exponent
  root0 := Elkies28.K28Z019.datum607.root
  root1 := Elkies28.K28Z019.datum608.root
  root2 := Elkies28.K28Z019.datum609.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67024, by decide⟩ ⟨67025, by decide⟩ ⟨67026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144820) = [(67024, 2), (67025, 2), (67026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum607 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum608 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum609 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum607 (mem335 Elkies28.K28Z019.datum607 hm0) ⟨67024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum608 (mem335 Elkies28.K28Z019.datum608 hm1) ⟨67025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum609 (mem335 Elkies28.K28Z019.datum609 hm2) ⟨67026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144820

namespace Row144821
local instance : Fact (Nat.Prime 844043) := ⟨Elkies28.K28Z019.datum613.prime⟩
noncomputable def split : SplitData 844043 where
  t0 := Elkies28.K28Z019.datum613.translatedRoot
  t1 := Elkies28.K28Z019.datum614.translatedRoot
  t2 := Elkies28.K28Z019.datum615.translatedRoot
  exponent := Elkies28.K28Z019.datum613.exponent
  root0 := Elkies28.K28Z019.datum613.root
  root1 := Elkies28.K28Z019.datum614.root
  root2 := Elkies28.K28Z019.datum615.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67030, by decide⟩ ⟨67031, by decide⟩ ⟨67032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144821) = [(67030, 2), (67031, 2), (67032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum613 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum614 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum615 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum613 (mem335 Elkies28.K28Z019.datum613 hm0) ⟨67030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum614 (mem335 Elkies28.K28Z019.datum614 hm1) ⟨67031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum615 (mem335 Elkies28.K28Z019.datum615 hm2) ⟨67032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144821

namespace Row144822
local instance : Fact (Nat.Prime 844117) := ⟨Elkies28.K28Z019.datum620.prime⟩
noncomputable def split : SplitData 844117 where
  t0 := Elkies28.K28Z019.datum620.translatedRoot
  t1 := Elkies28.K28Z019.datum621.translatedRoot
  t2 := Elkies28.K28Z019.datum622.translatedRoot
  exponent := Elkies28.K28Z019.datum620.exponent
  root0 := Elkies28.K28Z019.datum620.root
  root1 := Elkies28.K28Z019.datum621.root
  root2 := Elkies28.K28Z019.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67037, by decide⟩ ⟨67038, by decide⟩ ⟨67039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144822) = [(67037, 2), (67038, 2), (67039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum620 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum621 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum622 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum620 (mem335 Elkies28.K28Z019.datum620 hm0) ⟨67037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum621 (mem335 Elkies28.K28Z019.datum621 hm1) ⟨67038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum622 (mem335 Elkies28.K28Z019.datum622 hm2) ⟨67039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144822

namespace Row144823
local instance : Fact (Nat.Prime 844139) := ⟨Elkies28.K28Z019.datum624.prime⟩
noncomputable def split : SplitData 844139 where
  t0 := Elkies28.K28Z019.datum624.translatedRoot
  t1 := Elkies28.K28Z019.datum625.translatedRoot
  t2 := Elkies28.K28Z019.datum626.translatedRoot
  exponent := Elkies28.K28Z019.datum624.exponent
  root0 := Elkies28.K28Z019.datum624.root
  root1 := Elkies28.K28Z019.datum625.root
  root2 := Elkies28.K28Z019.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67041, by decide⟩ ⟨67042, by decide⟩ ⟨67043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144823) = [(67041, 2), (67042, 2), (67043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum624 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum625 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum626 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum624 (mem335 Elkies28.K28Z019.datum624 hm0) ⟨67041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum625 (mem335 Elkies28.K28Z019.datum625 hm1) ⟨67042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum626 (mem335 Elkies28.K28Z019.datum626 hm2) ⟨67043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144823

namespace Row144824
local instance : Fact (Nat.Prime 844157) := ⟨Elkies28.K28Z019.datum628.prime⟩
noncomputable def split : SplitData 844157 where
  t0 := Elkies28.K28Z019.datum628.translatedRoot
  t1 := Elkies28.K28Z019.datum629.translatedRoot
  t2 := Elkies28.K28Z019.datum630.translatedRoot
  exponent := Elkies28.K28Z019.datum628.exponent
  root0 := Elkies28.K28Z019.datum628.root
  root1 := Elkies28.K28Z019.datum629.root
  root2 := Elkies28.K28Z019.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67045, by decide⟩ ⟨67046, by decide⟩ ⟨67047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144824) = [(67045, 2), (67046, 2), (67047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum628 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum629 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum630 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum628 (mem335 Elkies28.K28Z019.datum628 hm0) ⟨67045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum629 (mem335 Elkies28.K28Z019.datum629 hm1) ⟨67046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum630 (mem335 Elkies28.K28Z019.datum630 hm2) ⟨67047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144824

namespace Row144825
local instance : Fact (Nat.Prime 844183) := ⟨Elkies28.K28Z019.datum632.prime⟩
noncomputable def split : SplitData 844183 where
  t0 := Elkies28.K28Z019.datum632.translatedRoot
  t1 := Elkies28.K28Z019.datum633.translatedRoot
  t2 := Elkies28.K28Z019.datum634.translatedRoot
  exponent := Elkies28.K28Z019.datum632.exponent
  root0 := Elkies28.K28Z019.datum632.root
  root1 := Elkies28.K28Z019.datum633.root
  root2 := Elkies28.K28Z019.datum634.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67049, by decide⟩ ⟨67050, by decide⟩ ⟨67051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144825) = [(67049, 2), (67050, 2), (67051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum632 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum633 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum634 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum632 (mem335 Elkies28.K28Z019.datum632 hm0) ⟨67049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum633 (mem335 Elkies28.K28Z019.datum633 hm1) ⟨67050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum634 (mem335 Elkies28.K28Z019.datum634 hm2) ⟨67051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144825

namespace Row144826
local instance : Fact (Nat.Prime 844511) := ⟨Elkies28.K28Z019.datum654.prime⟩
noncomputable def split : SplitData 844511 where
  t0 := Elkies28.K28Z019.datum654.translatedRoot
  t1 := Elkies28.K28Z019.datum655.translatedRoot
  t2 := Elkies28.K28Z019.datum656.translatedRoot
  exponent := Elkies28.K28Z019.datum654.exponent
  root0 := Elkies28.K28Z019.datum654.root
  root1 := Elkies28.K28Z019.datum655.root
  root2 := Elkies28.K28Z019.datum656.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67071, by decide⟩ ⟨67072, by decide⟩ ⟨67073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144826) = [(67071, 2), (67072, 2), (67073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum654 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum655 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum656 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum654 (mem335 Elkies28.K28Z019.datum654 hm0) ⟨67071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum655 (mem335 Elkies28.K28Z019.datum655 hm1) ⟨67072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum656 (mem335 Elkies28.K28Z019.datum656 hm2) ⟨67073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144826

namespace Row144827
local instance : Fact (Nat.Prime 844517) := ⟨Elkies28.K28Z019.datum657.prime⟩
noncomputable def split : SplitData 844517 where
  t0 := Elkies28.K28Z019.datum657.translatedRoot
  t1 := Elkies28.K28Z019.datum658.translatedRoot
  t2 := Elkies28.K28Z019.datum659.translatedRoot
  exponent := Elkies28.K28Z019.datum657.exponent
  root0 := Elkies28.K28Z019.datum657.root
  root1 := Elkies28.K28Z019.datum658.root
  root2 := Elkies28.K28Z019.datum659.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67074, by decide⟩ ⟨67075, by decide⟩ ⟨67076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144827) = [(67074, 2), (67075, 2), (67076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum657 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum658 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum659 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum657 (mem335 Elkies28.K28Z019.datum657 hm0) ⟨67074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum658 (mem335 Elkies28.K28Z019.datum658 hm1) ⟨67075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum659 (mem335 Elkies28.K28Z019.datum659 hm2) ⟨67076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144827

namespace Row144828
local instance : Fact (Nat.Prime 844609) := ⟨Elkies28.K28Z019.datum664.prime⟩
noncomputable def split : SplitData 844609 where
  t0 := Elkies28.K28Z019.datum664.translatedRoot
  t1 := Elkies28.K28Z019.datum665.translatedRoot
  t2 := Elkies28.K28Z019.datum666.translatedRoot
  exponent := Elkies28.K28Z019.datum664.exponent
  root0 := Elkies28.K28Z019.datum664.root
  root1 := Elkies28.K28Z019.datum665.root
  root2 := Elkies28.K28Z019.datum666.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67081, by decide⟩ ⟨67082, by decide⟩ ⟨67083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144828) = [(67081, 2), (67082, 2), (67083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum664 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum665 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum666 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum664 (mem335 Elkies28.K28Z019.datum664 hm0) ⟨67081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum665 (mem335 Elkies28.K28Z019.datum665 hm1) ⟨67082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum666 (mem335 Elkies28.K28Z019.datum666 hm2) ⟨67083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144828

namespace Row144829
local instance : Fact (Nat.Prime 844897) := ⟨Elkies28.K28Z019.datum678.prime⟩
noncomputable def split : SplitData 844897 where
  t0 := Elkies28.K28Z019.datum678.translatedRoot
  t1 := Elkies28.K28Z019.datum679.translatedRoot
  t2 := Elkies28.K28Z019.datum680.translatedRoot
  exponent := Elkies28.K28Z019.datum678.exponent
  root0 := Elkies28.K28Z019.datum678.root
  root1 := Elkies28.K28Z019.datum679.root
  root2 := Elkies28.K28Z019.datum680.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67095, by decide⟩ ⟨67096, by decide⟩ ⟨67097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144829) = [(67095, 2), (67096, 2), (67097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum678 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum679 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum680 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum678 (mem335 Elkies28.K28Z019.datum678 hm0) ⟨67095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum679 (mem335 Elkies28.K28Z019.datum679 hm1) ⟨67096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum680 (mem335 Elkies28.K28Z019.datum680 hm2) ⟨67097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144829

namespace Row144830
local instance : Fact (Nat.Prime 845099) := ⟨Elkies28.K28Z019.datum689.prime⟩
noncomputable def split : SplitData 845099 where
  t0 := Elkies28.K28Z019.datum689.translatedRoot
  t1 := Elkies28.K28Z019.datum690.translatedRoot
  t2 := Elkies28.K28Z019.datum691.translatedRoot
  exponent := Elkies28.K28Z019.datum689.exponent
  root0 := Elkies28.K28Z019.datum689.root
  root1 := Elkies28.K28Z019.datum690.root
  root2 := Elkies28.K28Z019.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67106, by decide⟩ ⟨67107, by decide⟩ ⟨67108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144830) = [(67106, 2), (67107, 2), (67108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum689 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum690 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum691 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum689 (mem335 Elkies28.K28Z019.datum689 hm0) ⟨67106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum690 (mem335 Elkies28.K28Z019.datum690 hm1) ⟨67107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum691 (mem335 Elkies28.K28Z019.datum691 hm2) ⟨67108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144830

namespace Row144831
local instance : Fact (Nat.Prime 845111) := ⟨Elkies28.K28Z019.datum692.prime⟩
noncomputable def split : SplitData 845111 where
  t0 := Elkies28.K28Z019.datum692.translatedRoot
  t1 := Elkies28.K28Z019.datum693.translatedRoot
  t2 := Elkies28.K28Z019.datum694.translatedRoot
  exponent := Elkies28.K28Z019.datum692.exponent
  root0 := Elkies28.K28Z019.datum692.root
  root1 := Elkies28.K28Z019.datum693.root
  root2 := Elkies28.K28Z019.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67109, by decide⟩ ⟨67110, by decide⟩ ⟨67111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144831) = [(67109, 2), (67110, 2), (67111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum692 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum693 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum694 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum692 (mem335 Elkies28.K28Z019.datum692 hm0) ⟨67109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum693 (mem335 Elkies28.K28Z019.datum693 hm1) ⟨67110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum694 (mem335 Elkies28.K28Z019.datum694 hm2) ⟨67111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144831

namespace Row144832
local instance : Fact (Nat.Prime 845179) := ⟨Elkies28.K28Z019.datum698.prime⟩
noncomputable def split : SplitData 845179 where
  t0 := Elkies28.K28Z019.datum698.translatedRoot
  t1 := Elkies28.K28Z019.datum699.translatedRoot
  t2 := Elkies28.K28Z019.datum700.translatedRoot
  exponent := Elkies28.K28Z019.datum698.exponent
  root0 := Elkies28.K28Z019.datum698.root
  root1 := Elkies28.K28Z019.datum699.root
  root2 := Elkies28.K28Z019.datum700.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67115, by decide⟩ ⟨67116, by decide⟩ ⟨67117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144832) = [(67115, 2), (67116, 2), (67117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum698 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum699 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum700 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum698 (mem335 Elkies28.K28Z019.datum698 hm0) ⟨67115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum699 (mem335 Elkies28.K28Z019.datum699 hm1) ⟨67116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum700 (mem335 Elkies28.K28Z019.datum700 hm2) ⟨67117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144832

namespace Row144833
local instance : Fact (Nat.Prime 845183) := ⟨Elkies28.K28Z019.datum701.prime⟩
noncomputable def split : SplitData 845183 where
  t0 := Elkies28.K28Z019.datum701.translatedRoot
  t1 := Elkies28.K28Z019.datum702.translatedRoot
  t2 := Elkies28.K28Z019.datum703.translatedRoot
  exponent := Elkies28.K28Z019.datum701.exponent
  root0 := Elkies28.K28Z019.datum701.root
  root1 := Elkies28.K28Z019.datum702.root
  root2 := Elkies28.K28Z019.datum703.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67118, by decide⟩ ⟨67119, by decide⟩ ⟨67120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144833) = [(67118, 2), (67119, 2), (67120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum701 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum702 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum703 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum701 (mem335 Elkies28.K28Z019.datum701 hm0) ⟨67118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum702 (mem335 Elkies28.K28Z019.datum702 hm1) ⟨67119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum703 (mem335 Elkies28.K28Z019.datum703 hm2) ⟨67120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144833

namespace Row144834
local instance : Fact (Nat.Prime 845231) := ⟨Elkies28.K28Z019.datum707.prime⟩
noncomputable def split : SplitData 845231 where
  t0 := Elkies28.K28Z019.datum707.translatedRoot
  t1 := Elkies28.K28Z019.datum708.translatedRoot
  t2 := Elkies28.K28Z019.datum709.translatedRoot
  exponent := Elkies28.K28Z019.datum707.exponent
  root0 := Elkies28.K28Z019.datum707.root
  root1 := Elkies28.K28Z019.datum708.root
  root2 := Elkies28.K28Z019.datum709.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67124, by decide⟩ ⟨67125, by decide⟩ ⟨67126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144834) = [(67124, 2), (67125, 2), (67126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum707 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum708 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum709 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum707 (mem335 Elkies28.K28Z019.datum707 hm0) ⟨67124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum708 (mem335 Elkies28.K28Z019.datum708 hm1) ⟨67125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum709 (mem335 Elkies28.K28Z019.datum709 hm2) ⟨67126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144834

namespace Row144835
local instance : Fact (Nat.Prime 845303) := ⟨Elkies28.K28Z019.datum710.prime⟩
noncomputable def split : SplitData 845303 where
  t0 := Elkies28.K28Z019.datum710.translatedRoot
  t1 := Elkies28.K28Z019.datum711.translatedRoot
  t2 := Elkies28.K28Z019.datum712.translatedRoot
  exponent := Elkies28.K28Z019.datum710.exponent
  root0 := Elkies28.K28Z019.datum710.root
  root1 := Elkies28.K28Z019.datum711.root
  root2 := Elkies28.K28Z019.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67127, by decide⟩ ⟨67128, by decide⟩ ⟨67129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144835) = [(67127, 2), (67128, 2), (67129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum710 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum711 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum712 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum710 (mem335 Elkies28.K28Z019.datum710 hm0) ⟨67127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum711 (mem335 Elkies28.K28Z019.datum711 hm1) ⟨67128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum712 (mem335 Elkies28.K28Z019.datum712 hm2) ⟨67129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144835

namespace Row144836
local instance : Fact (Nat.Prime 845357) := ⟨Elkies28.K28Z019.datum714.prime⟩
noncomputable def split : SplitData 845357 where
  t0 := Elkies28.K28Z019.datum714.translatedRoot
  t1 := Elkies28.K28Z019.datum715.translatedRoot
  t2 := Elkies28.K28Z019.datum716.translatedRoot
  exponent := Elkies28.K28Z019.datum714.exponent
  root0 := Elkies28.K28Z019.datum714.root
  root1 := Elkies28.K28Z019.datum715.root
  root2 := Elkies28.K28Z019.datum716.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67131, by decide⟩ ⟨67132, by decide⟩ ⟨67133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144836) = [(67131, 2), (67132, 2), (67133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum714 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum715 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum716 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum714 (mem335 Elkies28.K28Z019.datum714 hm0) ⟨67131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum715 (mem335 Elkies28.K28Z019.datum715 hm1) ⟨67132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum716 (mem335 Elkies28.K28Z019.datum716 hm2) ⟨67133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144836

namespace Row144837
local instance : Fact (Nat.Prime 845363) := ⟨Elkies28.K28Z019.datum717.prime⟩
noncomputable def split : SplitData 845363 where
  t0 := Elkies28.K28Z019.datum717.translatedRoot
  t1 := Elkies28.K28Z019.datum718.translatedRoot
  t2 := Elkies28.K28Z019.datum719.translatedRoot
  exponent := Elkies28.K28Z019.datum717.exponent
  root0 := Elkies28.K28Z019.datum717.root
  root1 := Elkies28.K28Z019.datum718.root
  root2 := Elkies28.K28Z019.datum719.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67134, by decide⟩ ⟨67135, by decide⟩ ⟨67136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144837) = [(67134, 2), (67135, 2), (67136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum717 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum718 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum719 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum717 (mem335 Elkies28.K28Z019.datum717 hm0) ⟨67134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum718 (mem335 Elkies28.K28Z019.datum718 hm1) ⟨67135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum719 (mem335 Elkies28.K28Z019.datum719 hm2) ⟨67136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144837

namespace Row144838
local instance : Fact (Nat.Prime 845431) := ⟨Elkies28.K28Z019.datum721.prime⟩
noncomputable def split : SplitData 845431 where
  t0 := Elkies28.K28Z019.datum721.translatedRoot
  t1 := Elkies28.K28Z019.datum722.translatedRoot
  t2 := Elkies28.K28Z019.datum723.translatedRoot
  exponent := Elkies28.K28Z019.datum721.exponent
  root0 := Elkies28.K28Z019.datum721.root
  root1 := Elkies28.K28Z019.datum722.root
  root2 := Elkies28.K28Z019.datum723.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67138, by decide⟩ ⟨67139, by decide⟩ ⟨67140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144838) = [(67138, 2), (67139, 2), (67140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum721 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum722 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum723 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum721 (mem335 Elkies28.K28Z019.datum721 hm0) ⟨67138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum722 (mem335 Elkies28.K28Z019.datum722 hm1) ⟨67139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum723 (mem335 Elkies28.K28Z019.datum723 hm2) ⟨67140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144838

namespace Row144839
local instance : Fact (Nat.Prime 845653) := ⟨Elkies28.K28Z019.datum732.prime⟩
noncomputable def split : SplitData 845653 where
  t0 := Elkies28.K28Z019.datum732.translatedRoot
  t1 := Elkies28.K28Z019.datum733.translatedRoot
  t2 := Elkies28.K28Z019.datum734.translatedRoot
  exponent := Elkies28.K28Z019.datum732.exponent
  root0 := Elkies28.K28Z019.datum732.root
  root1 := Elkies28.K28Z019.datum733.root
  root2 := Elkies28.K28Z019.datum734.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67149, by decide⟩ ⟨67150, by decide⟩ ⟨67151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144839) = [(67149, 2), (67150, 2), (67151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum732 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum733 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum734 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum732 (mem335 Elkies28.K28Z019.datum732 hm0) ⟨67149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum733 (mem335 Elkies28.K28Z019.datum733 hm1) ⟨67150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum734 (mem335 Elkies28.K28Z019.datum734 hm2) ⟨67151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144839

namespace Row144840
local instance : Fact (Nat.Prime 845771) := ⟨Elkies28.K28Z019.datum738.prime⟩
noncomputable def split : SplitData 845771 where
  t0 := Elkies28.K28Z019.datum738.translatedRoot
  t1 := Elkies28.K28Z019.datum739.translatedRoot
  t2 := Elkies28.K28Z019.datum740.translatedRoot
  exponent := Elkies28.K28Z019.datum738.exponent
  root0 := Elkies28.K28Z019.datum738.root
  root1 := Elkies28.K28Z019.datum739.root
  root2 := Elkies28.K28Z019.datum740.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67155, by decide⟩ ⟨67156, by decide⟩ ⟨67157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144840) = [(67155, 2), (67156, 2), (67157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum738 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum739 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum740 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum738 (mem335 Elkies28.K28Z019.datum738 hm0) ⟨67155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum739 (mem335 Elkies28.K28Z019.datum739 hm1) ⟨67156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum740 (mem335 Elkies28.K28Z019.datum740 hm2) ⟨67157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144840

namespace Row144841
local instance : Fact (Nat.Prime 845777) := ⟨Elkies28.K28Z019.datum741.prime⟩
noncomputable def split : SplitData 845777 where
  t0 := Elkies28.K28Z019.datum741.translatedRoot
  t1 := Elkies28.K28Z019.datum742.translatedRoot
  t2 := Elkies28.K28Z019.datum743.translatedRoot
  exponent := Elkies28.K28Z019.datum741.exponent
  root0 := Elkies28.K28Z019.datum741.root
  root1 := Elkies28.K28Z019.datum742.root
  root2 := Elkies28.K28Z019.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67158, by decide⟩ ⟨67159, by decide⟩ ⟨67160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144841) = [(67158, 2), (67159, 2), (67160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum741 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum742 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum743 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum741 (mem335 Elkies28.K28Z019.datum741 hm0) ⟨67158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum742 (mem335 Elkies28.K28Z019.datum742 hm1) ⟨67159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum743 (mem335 Elkies28.K28Z019.datum743 hm2) ⟨67160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144841

namespace Row144842
local instance : Fact (Nat.Prime 845809) := ⟨Elkies28.K28Z019.datum744.prime⟩
noncomputable def split : SplitData 845809 where
  t0 := Elkies28.K28Z019.datum744.translatedRoot
  t1 := Elkies28.K28Z019.datum745.translatedRoot
  t2 := Elkies28.K28Z019.datum746.translatedRoot
  exponent := Elkies28.K28Z019.datum744.exponent
  root0 := Elkies28.K28Z019.datum744.root
  root1 := Elkies28.K28Z019.datum745.root
  root2 := Elkies28.K28Z019.datum746.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67161, by decide⟩ ⟨67162, by decide⟩ ⟨67163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144842) = [(67161, 2), (67162, 2), (67163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum744 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum745 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum746 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum744 (mem335 Elkies28.K28Z019.datum744 hm0) ⟨67161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum745 (mem335 Elkies28.K28Z019.datum745 hm1) ⟨67162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum746 (mem335 Elkies28.K28Z019.datum746 hm2) ⟨67163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144842

namespace Row144843
local instance : Fact (Nat.Prime 845863) := ⟨Elkies28.K28Z019.datum748.prime⟩
noncomputable def split : SplitData 845863 where
  t0 := Elkies28.K28Z019.datum748.translatedRoot
  t1 := Elkies28.K28Z019.datum749.translatedRoot
  t2 := Elkies28.K28Z019.datum750.translatedRoot
  exponent := Elkies28.K28Z019.datum748.exponent
  root0 := Elkies28.K28Z019.datum748.root
  root1 := Elkies28.K28Z019.datum749.root
  root2 := Elkies28.K28Z019.datum750.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67165, by decide⟩ ⟨67166, by decide⟩ ⟨67167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144843) = [(67165, 2), (67166, 2), (67167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum748 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum749 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum750 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum748 (mem335 Elkies28.K28Z019.datum748 hm0) ⟨67165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum749 (mem335 Elkies28.K28Z019.datum749 hm1) ⟨67166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum750 (mem335 Elkies28.K28Z019.datum750 hm2) ⟨67167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144843

namespace Row144844
local instance : Fact (Nat.Prime 845927) := ⟨Elkies28.K28Z019.datum754.prime⟩
noncomputable def split : SplitData 845927 where
  t0 := Elkies28.K28Z019.datum754.translatedRoot
  t1 := Elkies28.K28Z019.datum755.translatedRoot
  t2 := Elkies28.K28Z019.datum756.translatedRoot
  exponent := Elkies28.K28Z019.datum754.exponent
  root0 := Elkies28.K28Z019.datum754.root
  root1 := Elkies28.K28Z019.datum755.root
  root2 := Elkies28.K28Z019.datum756.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67171, by decide⟩ ⟨67172, by decide⟩ ⟨67173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144844) = [(67171, 2), (67172, 2), (67173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum754 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum755 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum756 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum754 (mem335 Elkies28.K28Z019.datum754 hm0) ⟨67171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum755 (mem335 Elkies28.K28Z019.datum755 hm1) ⟨67172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum756 (mem335 Elkies28.K28Z019.datum756 hm2) ⟨67173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144844

namespace Row144845
local instance : Fact (Nat.Prime 845951) := ⟨Elkies28.K28Z019.datum758.prime⟩
noncomputable def split : SplitData 845951 where
  t0 := Elkies28.K28Z019.datum758.translatedRoot
  t1 := Elkies28.K28Z019.datum759.translatedRoot
  t2 := Elkies28.K28Z019.datum760.translatedRoot
  exponent := Elkies28.K28Z019.datum758.exponent
  root0 := Elkies28.K28Z019.datum758.root
  root1 := Elkies28.K28Z019.datum759.root
  root2 := Elkies28.K28Z019.datum760.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67175, by decide⟩ ⟨67176, by decide⟩ ⟨67177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144845) = [(67175, 2), (67176, 2), (67177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum758 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum759 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum760 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum758 (mem335 Elkies28.K28Z019.datum758 hm0) ⟨67175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum759 (mem335 Elkies28.K28Z019.datum759 hm1) ⟨67176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum760 (mem335 Elkies28.K28Z019.datum760 hm2) ⟨67177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144845

namespace Row144846
local instance : Fact (Nat.Prime 846067) := ⟨Elkies28.K28Z019.datum767.prime⟩
noncomputable def split : SplitData 846067 where
  t0 := Elkies28.K28Z019.datum767.translatedRoot
  t1 := Elkies28.K28Z019.datum768.translatedRoot
  t2 := Elkies28.K28Z019.datum769.translatedRoot
  exponent := Elkies28.K28Z019.datum767.exponent
  root0 := Elkies28.K28Z019.datum767.root
  root1 := Elkies28.K28Z019.datum768.root
  root2 := Elkies28.K28Z019.datum769.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67184, by decide⟩ ⟨67185, by decide⟩ ⟨67186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144846) = [(67184, 2), (67185, 2), (67186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum767 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum768 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum769 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum767 (mem335 Elkies28.K28Z019.datum767 hm0) ⟨67184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum768 (mem335 Elkies28.K28Z019.datum768 hm1) ⟨67185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum769 (mem335 Elkies28.K28Z019.datum769 hm2) ⟨67186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144846

namespace Row144847
local instance : Fact (Nat.Prime 846179) := ⟨Elkies28.K28Z019.datum773.prime⟩
noncomputable def split : SplitData 846179 where
  t0 := Elkies28.K28Z019.datum773.translatedRoot
  t1 := Elkies28.K28Z019.datum774.translatedRoot
  t2 := Elkies28.K28Z019.datum775.translatedRoot
  exponent := Elkies28.K28Z019.datum773.exponent
  root0 := Elkies28.K28Z019.datum773.root
  root1 := Elkies28.K28Z019.datum774.root
  root2 := Elkies28.K28Z019.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67190, by decide⟩ ⟨67191, by decide⟩ ⟨67192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144847) = [(67190, 2), (67191, 2), (67192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum773 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum774 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum775 ∈ Elkies28.K28C335.rawData := by simp [Elkies28.K28C335.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum773 (mem335 Elkies28.K28Z019.datum773 hm0) ⟨67190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum774 (mem335 Elkies28.K28Z019.datum774 hm1) ⟨67191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum775 (mem335 Elkies28.K28Z019.datum775 hm2) ⟨67192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144847

def part000 : List (Fin 149155) := [rowFin 144748, rowFin 144749, rowFin 144750, rowFin 144751, rowFin 144752, rowFin 144753, rowFin 144754, rowFin 144755, rowFin 144756, rowFin 144757]

def part001 : List (Fin 149155) := [rowFin 144758, rowFin 144759, rowFin 144760, rowFin 144761, rowFin 144762, rowFin 144763, rowFin 144764, rowFin 144765, rowFin 144766, rowFin 144767]

def part002 : List (Fin 149155) := [rowFin 144768, rowFin 144769, rowFin 144770, rowFin 144771, rowFin 144772, rowFin 144773, rowFin 144774, rowFin 144775, rowFin 144776, rowFin 144777]

def part003 : List (Fin 149155) := [rowFin 144778, rowFin 144779, rowFin 144780, rowFin 144781, rowFin 144782, rowFin 144783, rowFin 144784, rowFin 144785, rowFin 144786, rowFin 144787]

def part004 : List (Fin 149155) := [rowFin 144788, rowFin 144789, rowFin 144790, rowFin 144791, rowFin 144792, rowFin 144793, rowFin 144794, rowFin 144795, rowFin 144796, rowFin 144797]

def part005 : List (Fin 149155) := [rowFin 144798, rowFin 144799, rowFin 144800, rowFin 144801, rowFin 144802, rowFin 144803, rowFin 144804, rowFin 144805, rowFin 144806, rowFin 144807]

def part006 : List (Fin 149155) := [rowFin 144808, rowFin 144809, rowFin 144810, rowFin 144811, rowFin 144812, rowFin 144813, rowFin 144814, rowFin 144815, rowFin 144816, rowFin 144817]

def part007 : List (Fin 149155) := [rowFin 144818, rowFin 144819, rowFin 144820, rowFin 144821, rowFin 144822, rowFin 144823, rowFin 144824, rowFin 144825, rowFin 144826, rowFin 144827]

def part008 : List (Fin 149155) := [rowFin 144828, rowFin 144829, rowFin 144830, rowFin 144831, rowFin 144832, rowFin 144833, rowFin 144834, rowFin 144835, rowFin 144836, rowFin 144837]

def part009 : List (Fin 149155) := [rowFin 144838, rowFin 144839, rowFin 144840, rowFin 144841, rowFin 144842, rowFin 144843, rowFin 144844, rowFin 144845, rowFin 144846, rowFin 144847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144748.done (And.intro Row144749.done (And.intro Row144750.done (And.intro Row144751.done (And.intro Row144752.done (And.intro Row144753.done (And.intro Row144754.done (And.intro Row144755.done (And.intro Row144756.done (Row144757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144758.done (And.intro Row144759.done (And.intro Row144760.done (And.intro Row144761.done (And.intro Row144762.done (And.intro Row144763.done (And.intro Row144764.done (And.intro Row144765.done (And.intro Row144766.done (Row144767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144768.done (And.intro Row144769.done (And.intro Row144770.done (And.intro Row144771.done (And.intro Row144772.done (And.intro Row144773.done (And.intro Row144774.done (And.intro Row144775.done (And.intro Row144776.done (Row144777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144778.done (And.intro Row144779.done (And.intro Row144780.done (And.intro Row144781.done (And.intro Row144782.done (And.intro Row144783.done (And.intro Row144784.done (And.intro Row144785.done (And.intro Row144786.done (Row144787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144788.done (And.intro Row144789.done (And.intro Row144790.done (And.intro Row144791.done (And.intro Row144792.done (And.intro Row144793.done (And.intro Row144794.done (And.intro Row144795.done (And.intro Row144796.done (Row144797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144798.done (And.intro Row144799.done (And.intro Row144800.done (And.intro Row144801.done (And.intro Row144802.done (And.intro Row144803.done (And.intro Row144804.done (And.intro Row144805.done (And.intro Row144806.done (Row144807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144808.done (And.intro Row144809.done (And.intro Row144810.done (And.intro Row144811.done (And.intro Row144812.done (And.intro Row144813.done (And.intro Row144814.done (And.intro Row144815.done (And.intro Row144816.done (Row144817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144818.done (And.intro Row144819.done (And.intro Row144820.done (And.intro Row144821.done (And.intro Row144822.done (And.intro Row144823.done (And.intro Row144824.done (And.intro Row144825.done (And.intro Row144826.done (Row144827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144828.done (And.intro Row144829.done (And.intro Row144830.done (And.intro Row144831.done (And.intro Row144832.done (And.intro Row144833.done (And.intro Row144834.done (And.intro Row144835.done (And.intro Row144836.done (Row144837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144838.done (And.intro Row144839.done (And.intro Row144840.done (And.intro Row144841.done (And.intro Row144842.done (And.intro Row144843.done (And.intro Row144844.done (And.intro Row144845.done (And.intro Row144846.done (Row144847.done)))))))))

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
end Elkies28.ScalarShards.G112
