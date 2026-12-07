import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z019
import roots.K28Z020

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G113
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem336 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C336.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

private lemma mem337 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C337.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem338 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C338.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row144848
local instance : Fact (Nat.Prime 846353) := ⟨Elkies28.K28Z019.datum784.prime⟩
noncomputable def split : SplitData 846353 where
  t0 := Elkies28.K28Z019.datum784.translatedRoot
  t1 := Elkies28.K28Z019.datum785.translatedRoot
  t2 := Elkies28.K28Z019.datum786.translatedRoot
  exponent := Elkies28.K28Z019.datum784.exponent
  root0 := Elkies28.K28Z019.datum784.root
  root1 := Elkies28.K28Z019.datum785.root
  root2 := Elkies28.K28Z019.datum786.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67201, by decide⟩ ⟨67202, by decide⟩ ⟨67203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144848) = [(67201, 2), (67202, 2), (67203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum784 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum785 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum786 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum784 (mem336 Elkies28.K28Z019.datum784 hm0) ⟨67201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum785 (mem336 Elkies28.K28Z019.datum785 hm1) ⟨67202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum786 (mem336 Elkies28.K28Z019.datum786 hm2) ⟨67203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144848

namespace Row144849
local instance : Fact (Nat.Prime 846361) := ⟨Elkies28.K28Z019.datum787.prime⟩
noncomputable def split : SplitData 846361 where
  t0 := Elkies28.K28Z019.datum787.translatedRoot
  t1 := Elkies28.K28Z019.datum788.translatedRoot
  t2 := Elkies28.K28Z019.datum789.translatedRoot
  exponent := Elkies28.K28Z019.datum787.exponent
  root0 := Elkies28.K28Z019.datum787.root
  root1 := Elkies28.K28Z019.datum788.root
  root2 := Elkies28.K28Z019.datum789.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67204, by decide⟩ ⟨67205, by decide⟩ ⟨67206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144849) = [(67204, 2), (67205, 2), (67206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum787 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum788 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum789 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum787 (mem336 Elkies28.K28Z019.datum787 hm0) ⟨67204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum788 (mem336 Elkies28.K28Z019.datum788 hm1) ⟨67205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum789 (mem336 Elkies28.K28Z019.datum789 hm2) ⟨67206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144849

namespace Row144850
local instance : Fact (Nat.Prime 846499) := ⟨Elkies28.K28Z019.datum797.prime⟩
noncomputable def split : SplitData 846499 where
  t0 := Elkies28.K28Z019.datum797.translatedRoot
  t1 := Elkies28.K28Z019.datum798.translatedRoot
  t2 := Elkies28.K28Z019.datum799.translatedRoot
  exponent := Elkies28.K28Z019.datum797.exponent
  root0 := Elkies28.K28Z019.datum797.root
  root1 := Elkies28.K28Z019.datum798.root
  root2 := Elkies28.K28Z019.datum799.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67214, by decide⟩ ⟨67215, by decide⟩ ⟨67216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144850) = [(67214, 2), (67215, 2), (67216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum797 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum798 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum799 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum797 (mem336 Elkies28.K28Z019.datum797 hm0) ⟨67214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum798 (mem336 Elkies28.K28Z019.datum798 hm1) ⟨67215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum799 (mem336 Elkies28.K28Z019.datum799 hm2) ⟨67216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144850

namespace Row144851
local instance : Fact (Nat.Prime 846661) := ⟨Elkies28.K28Z019.datum804.prime⟩
noncomputable def split : SplitData 846661 where
  t0 := Elkies28.K28Z019.datum804.translatedRoot
  t1 := Elkies28.K28Z019.datum805.translatedRoot
  t2 := Elkies28.K28Z019.datum806.translatedRoot
  exponent := Elkies28.K28Z019.datum804.exponent
  root0 := Elkies28.K28Z019.datum804.root
  root1 := Elkies28.K28Z019.datum805.root
  root2 := Elkies28.K28Z019.datum806.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67221, by decide⟩ ⟨67222, by decide⟩ ⟨67223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144851) = [(67221, 2), (67222, 2), (67223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum804 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum805 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum806 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum804 (mem336 Elkies28.K28Z019.datum804 hm0) ⟨67221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum805 (mem336 Elkies28.K28Z019.datum805 hm1) ⟨67222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum806 (mem336 Elkies28.K28Z019.datum806 hm2) ⟨67223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144851

namespace Row144852
local instance : Fact (Nat.Prime 846667) := ⟨Elkies28.K28Z019.datum807.prime⟩
noncomputable def split : SplitData 846667 where
  t0 := Elkies28.K28Z019.datum807.translatedRoot
  t1 := Elkies28.K28Z019.datum808.translatedRoot
  t2 := Elkies28.K28Z019.datum809.translatedRoot
  exponent := Elkies28.K28Z019.datum807.exponent
  root0 := Elkies28.K28Z019.datum807.root
  root1 := Elkies28.K28Z019.datum808.root
  root2 := Elkies28.K28Z019.datum809.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67224, by decide⟩ ⟨67225, by decide⟩ ⟨67226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144852) = [(67224, 2), (67225, 2), (67226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum807 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum808 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum809 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum807 (mem336 Elkies28.K28Z019.datum807 hm0) ⟨67224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum808 (mem336 Elkies28.K28Z019.datum808 hm1) ⟨67225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum809 (mem336 Elkies28.K28Z019.datum809 hm2) ⟨67226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144852

namespace Row144853
local instance : Fact (Nat.Prime 846721) := ⟨Elkies28.K28Z019.datum812.prime⟩
noncomputable def split : SplitData 846721 where
  t0 := Elkies28.K28Z019.datum812.translatedRoot
  t1 := Elkies28.K28Z019.datum813.translatedRoot
  t2 := Elkies28.K28Z019.datum814.translatedRoot
  exponent := Elkies28.K28Z019.datum812.exponent
  root0 := Elkies28.K28Z019.datum812.root
  root1 := Elkies28.K28Z019.datum813.root
  root2 := Elkies28.K28Z019.datum814.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67229, by decide⟩ ⟨67230, by decide⟩ ⟨67231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144853) = [(67229, 2), (67230, 2), (67231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum812 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum813 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum814 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum812 (mem336 Elkies28.K28Z019.datum812 hm0) ⟨67229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum813 (mem336 Elkies28.K28Z019.datum813 hm1) ⟨67230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum814 (mem336 Elkies28.K28Z019.datum814 hm2) ⟨67231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144853

namespace Row144854
local instance : Fact (Nat.Prime 846823) := ⟨Elkies28.K28Z019.datum815.prime⟩
noncomputable def split : SplitData 846823 where
  t0 := Elkies28.K28Z019.datum815.translatedRoot
  t1 := Elkies28.K28Z019.datum816.translatedRoot
  t2 := Elkies28.K28Z019.datum817.translatedRoot
  exponent := Elkies28.K28Z019.datum815.exponent
  root0 := Elkies28.K28Z019.datum815.root
  root1 := Elkies28.K28Z019.datum816.root
  root2 := Elkies28.K28Z019.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67232, by decide⟩ ⟨67233, by decide⟩ ⟨67234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144854) = [(67232, 2), (67233, 2), (67234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum815 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum816 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum817 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum815 (mem336 Elkies28.K28Z019.datum815 hm0) ⟨67232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum816 (mem336 Elkies28.K28Z019.datum816 hm1) ⟨67233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum817 (mem336 Elkies28.K28Z019.datum817 hm2) ⟨67234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144854

namespace Row144855
local instance : Fact (Nat.Prime 846851) := ⟨Elkies28.K28Z019.datum819.prime⟩
noncomputable def split : SplitData 846851 where
  t0 := Elkies28.K28Z019.datum819.translatedRoot
  t1 := Elkies28.K28Z019.datum820.translatedRoot
  t2 := Elkies28.K28Z019.datum821.translatedRoot
  exponent := Elkies28.K28Z019.datum819.exponent
  root0 := Elkies28.K28Z019.datum819.root
  root1 := Elkies28.K28Z019.datum820.root
  root2 := Elkies28.K28Z019.datum821.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67236, by decide⟩ ⟨67237, by decide⟩ ⟨67238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144855) = [(67236, 2), (67237, 2), (67238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum819 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum820 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum821 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum819 (mem336 Elkies28.K28Z019.datum819 hm0) ⟨67236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum820 (mem336 Elkies28.K28Z019.datum820 hm1) ⟨67237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum821 (mem336 Elkies28.K28Z019.datum821 hm2) ⟨67238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144855

namespace Row144856
local instance : Fact (Nat.Prime 846877) := ⟨Elkies28.K28Z019.datum824.prime⟩
noncomputable def split : SplitData 846877 where
  t0 := Elkies28.K28Z019.datum824.translatedRoot
  t1 := Elkies28.K28Z019.datum825.translatedRoot
  t2 := Elkies28.K28Z019.datum826.translatedRoot
  exponent := Elkies28.K28Z019.datum824.exponent
  root0 := Elkies28.K28Z019.datum824.root
  root1 := Elkies28.K28Z019.datum825.root
  root2 := Elkies28.K28Z019.datum826.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67241, by decide⟩ ⟨67242, by decide⟩ ⟨67243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144856) = [(67241, 2), (67242, 2), (67243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum824 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum825 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum826 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum824 (mem336 Elkies28.K28Z019.datum824 hm0) ⟨67241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum825 (mem336 Elkies28.K28Z019.datum825 hm1) ⟨67242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum826 (mem336 Elkies28.K28Z019.datum826 hm2) ⟨67243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144856

namespace Row144857
local instance : Fact (Nat.Prime 846943) := ⟨Elkies28.K28Z019.datum829.prime⟩
noncomputable def split : SplitData 846943 where
  t0 := Elkies28.K28Z019.datum829.translatedRoot
  t1 := Elkies28.K28Z019.datum830.translatedRoot
  t2 := Elkies28.K28Z019.datum831.translatedRoot
  exponent := Elkies28.K28Z019.datum829.exponent
  root0 := Elkies28.K28Z019.datum829.root
  root1 := Elkies28.K28Z019.datum830.root
  root2 := Elkies28.K28Z019.datum831.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67246, by decide⟩ ⟨67247, by decide⟩ ⟨67248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144857) = [(67246, 2), (67247, 2), (67248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum829 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum830 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum831 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum829 (mem336 Elkies28.K28Z019.datum829 hm0) ⟨67246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum830 (mem336 Elkies28.K28Z019.datum830 hm1) ⟨67247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum831 (mem336 Elkies28.K28Z019.datum831 hm2) ⟨67248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144857

namespace Row144858
local instance : Fact (Nat.Prime 846977) := ⟨Elkies28.K28Z019.datum835.prime⟩
noncomputable def split : SplitData 846977 where
  t0 := Elkies28.K28Z019.datum835.translatedRoot
  t1 := Elkies28.K28Z019.datum836.translatedRoot
  t2 := Elkies28.K28Z019.datum837.translatedRoot
  exponent := Elkies28.K28Z019.datum835.exponent
  root0 := Elkies28.K28Z019.datum835.root
  root1 := Elkies28.K28Z019.datum836.root
  root2 := Elkies28.K28Z019.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67252, by decide⟩ ⟨67253, by decide⟩ ⟨67254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144858) = [(67252, 2), (67253, 2), (67254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum835 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum836 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum837 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum835 (mem336 Elkies28.K28Z019.datum835 hm0) ⟨67252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum836 (mem336 Elkies28.K28Z019.datum836 hm1) ⟨67253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum837 (mem336 Elkies28.K28Z019.datum837 hm2) ⟨67254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144858

namespace Row144859
local instance : Fact (Nat.Prime 847193) := ⟨Elkies28.K28Z019.datum848.prime⟩
noncomputable def split : SplitData 847193 where
  t0 := Elkies28.K28Z019.datum848.translatedRoot
  t1 := Elkies28.K28Z019.datum849.translatedRoot
  t2 := Elkies28.K28Z019.datum850.translatedRoot
  exponent := Elkies28.K28Z019.datum848.exponent
  root0 := Elkies28.K28Z019.datum848.root
  root1 := Elkies28.K28Z019.datum849.root
  root2 := Elkies28.K28Z019.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67265, by decide⟩ ⟨67266, by decide⟩ ⟨67267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144859) = [(67265, 2), (67266, 2), (67267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum848 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum849 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum850 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum848 (mem336 Elkies28.K28Z019.datum848 hm0) ⟨67265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum849 (mem336 Elkies28.K28Z019.datum849 hm1) ⟨67266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum850 (mem336 Elkies28.K28Z019.datum850 hm2) ⟨67267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144859

namespace Row144860
local instance : Fact (Nat.Prime 847237) := ⟨Elkies28.K28Z019.datum853.prime⟩
noncomputable def split : SplitData 847237 where
  t0 := Elkies28.K28Z019.datum853.translatedRoot
  t1 := Elkies28.K28Z019.datum854.translatedRoot
  t2 := Elkies28.K28Z019.datum855.translatedRoot
  exponent := Elkies28.K28Z019.datum853.exponent
  root0 := Elkies28.K28Z019.datum853.root
  root1 := Elkies28.K28Z019.datum854.root
  root2 := Elkies28.K28Z019.datum855.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67270, by decide⟩ ⟨67271, by decide⟩ ⟨67272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144860) = [(67270, 2), (67271, 2), (67272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum853 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum854 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum855 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum853 (mem336 Elkies28.K28Z019.datum853 hm0) ⟨67270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum854 (mem336 Elkies28.K28Z019.datum854 hm1) ⟨67271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum855 (mem336 Elkies28.K28Z019.datum855 hm2) ⟨67272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144860

namespace Row144861
local instance : Fact (Nat.Prime 847309) := ⟨Elkies28.K28Z019.datum861.prime⟩
noncomputable def split : SplitData 847309 where
  t0 := Elkies28.K28Z019.datum861.translatedRoot
  t1 := Elkies28.K28Z019.datum862.translatedRoot
  t2 := Elkies28.K28Z019.datum863.translatedRoot
  exponent := Elkies28.K28Z019.datum861.exponent
  root0 := Elkies28.K28Z019.datum861.root
  root1 := Elkies28.K28Z019.datum862.root
  root2 := Elkies28.K28Z019.datum863.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67278, by decide⟩ ⟨67279, by decide⟩ ⟨67280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144861) = [(67278, 2), (67279, 2), (67280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum861 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum862 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum863 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum861 (mem336 Elkies28.K28Z019.datum861 hm0) ⟨67278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum862 (mem336 Elkies28.K28Z019.datum862 hm1) ⟨67279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum863 (mem336 Elkies28.K28Z019.datum863 hm2) ⟨67280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144861

namespace Row144862
local instance : Fact (Nat.Prime 847367) := ⟨Elkies28.K28Z019.datum866.prime⟩
noncomputable def split : SplitData 847367 where
  t0 := Elkies28.K28Z019.datum866.translatedRoot
  t1 := Elkies28.K28Z019.datum867.translatedRoot
  t2 := Elkies28.K28Z019.datum868.translatedRoot
  exponent := Elkies28.K28Z019.datum866.exponent
  root0 := Elkies28.K28Z019.datum866.root
  root1 := Elkies28.K28Z019.datum867.root
  root2 := Elkies28.K28Z019.datum868.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67283, by decide⟩ ⟨67284, by decide⟩ ⟨67285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144862) = [(67283, 2), (67284, 2), (67285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum866 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum867 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum868 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum866 (mem336 Elkies28.K28Z019.datum866 hm0) ⟨67283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum867 (mem336 Elkies28.K28Z019.datum867 hm1) ⟨67284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum868 (mem336 Elkies28.K28Z019.datum868 hm2) ⟨67285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144862

namespace Row144863
local instance : Fact (Nat.Prime 847537) := ⟨Elkies28.K28Z019.datum875.prime⟩
noncomputable def split : SplitData 847537 where
  t0 := Elkies28.K28Z019.datum875.translatedRoot
  t1 := Elkies28.K28Z019.datum876.translatedRoot
  t2 := Elkies28.K28Z019.datum877.translatedRoot
  exponent := Elkies28.K28Z019.datum875.exponent
  root0 := Elkies28.K28Z019.datum875.root
  root1 := Elkies28.K28Z019.datum876.root
  root2 := Elkies28.K28Z019.datum877.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67292, by decide⟩ ⟨67293, by decide⟩ ⟨67294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144863) = [(67292, 2), (67293, 2), (67294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum875 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum876 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum877 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum875 (mem336 Elkies28.K28Z019.datum875 hm0) ⟨67292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum876 (mem336 Elkies28.K28Z019.datum876 hm1) ⟨67293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum877 (mem336 Elkies28.K28Z019.datum877 hm2) ⟨67294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144863

namespace Row144864
local instance : Fact (Nat.Prime 847657) := ⟨Elkies28.K28Z019.datum881.prime⟩
noncomputable def split : SplitData 847657 where
  t0 := Elkies28.K28Z019.datum881.translatedRoot
  t1 := Elkies28.K28Z019.datum882.translatedRoot
  t2 := Elkies28.K28Z019.datum883.translatedRoot
  exponent := Elkies28.K28Z019.datum881.exponent
  root0 := Elkies28.K28Z019.datum881.root
  root1 := Elkies28.K28Z019.datum882.root
  root2 := Elkies28.K28Z019.datum883.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67298, by decide⟩ ⟨67299, by decide⟩ ⟨67300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144864) = [(67298, 2), (67299, 2), (67300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum881 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum882 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum883 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum881 (mem336 Elkies28.K28Z019.datum881 hm0) ⟨67298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum882 (mem336 Elkies28.K28Z019.datum882 hm1) ⟨67299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum883 (mem336 Elkies28.K28Z019.datum883 hm2) ⟨67300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144864

namespace Row144865
local instance : Fact (Nat.Prime 847727) := ⟨Elkies28.K28Z019.datum887.prime⟩
noncomputable def split : SplitData 847727 where
  t0 := Elkies28.K28Z019.datum887.translatedRoot
  t1 := Elkies28.K28Z019.datum888.translatedRoot
  t2 := Elkies28.K28Z019.datum889.translatedRoot
  exponent := Elkies28.K28Z019.datum887.exponent
  root0 := Elkies28.K28Z019.datum887.root
  root1 := Elkies28.K28Z019.datum888.root
  root2 := Elkies28.K28Z019.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67304, by decide⟩ ⟨67305, by decide⟩ ⟨67306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144865) = [(67304, 2), (67305, 2), (67306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum887 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum888 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum889 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum887 (mem336 Elkies28.K28Z019.datum887 hm0) ⟨67304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum888 (mem336 Elkies28.K28Z019.datum888 hm1) ⟨67305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum889 (mem336 Elkies28.K28Z019.datum889 hm2) ⟨67306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144865

namespace Row144866
local instance : Fact (Nat.Prime 847787) := ⟨Elkies28.K28Z019.datum891.prime⟩
noncomputable def split : SplitData 847787 where
  t0 := Elkies28.K28Z019.datum891.translatedRoot
  t1 := Elkies28.K28Z019.datum892.translatedRoot
  t2 := Elkies28.K28Z019.datum893.translatedRoot
  exponent := Elkies28.K28Z019.datum891.exponent
  root0 := Elkies28.K28Z019.datum891.root
  root1 := Elkies28.K28Z019.datum892.root
  root2 := Elkies28.K28Z019.datum893.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67308, by decide⟩ ⟨67309, by decide⟩ ⟨67310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144866) = [(67308, 2), (67309, 2), (67310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum891 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum892 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum893 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum891 (mem336 Elkies28.K28Z019.datum891 hm0) ⟨67308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum892 (mem336 Elkies28.K28Z019.datum892 hm1) ⟨67309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum893 (mem336 Elkies28.K28Z019.datum893 hm2) ⟨67310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144866

namespace Row144867
local instance : Fact (Nat.Prime 847817) := ⟨Elkies28.K28Z019.datum895.prime⟩
noncomputable def split : SplitData 847817 where
  t0 := Elkies28.K28Z019.datum895.translatedRoot
  t1 := Elkies28.K28Z019.datum896.translatedRoot
  t2 := Elkies28.K28Z019.datum897.translatedRoot
  exponent := Elkies28.K28Z019.datum895.exponent
  root0 := Elkies28.K28Z019.datum895.root
  root1 := Elkies28.K28Z019.datum896.root
  root2 := Elkies28.K28Z019.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67312, by decide⟩ ⟨67313, by decide⟩ ⟨67314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144867) = [(67312, 2), (67313, 2), (67314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum895 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum896 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum897 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum895 (mem336 Elkies28.K28Z019.datum895 hm0) ⟨67312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum896 (mem336 Elkies28.K28Z019.datum896 hm1) ⟨67313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum897 (mem336 Elkies28.K28Z019.datum897 hm2) ⟨67314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144867

namespace Row144868
local instance : Fact (Nat.Prime 847969) := ⟨Elkies28.K28Z019.datum904.prime⟩
noncomputable def split : SplitData 847969 where
  t0 := Elkies28.K28Z019.datum904.translatedRoot
  t1 := Elkies28.K28Z019.datum905.translatedRoot
  t2 := Elkies28.K28Z019.datum906.translatedRoot
  exponent := Elkies28.K28Z019.datum904.exponent
  root0 := Elkies28.K28Z019.datum904.root
  root1 := Elkies28.K28Z019.datum905.root
  root2 := Elkies28.K28Z019.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67321, by decide⟩ ⟨67322, by decide⟩ ⟨67323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144868) = [(67321, 2), (67322, 2), (67323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum904 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum905 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum906 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum904 (mem336 Elkies28.K28Z019.datum904 hm0) ⟨67321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum905 (mem336 Elkies28.K28Z019.datum905 hm1) ⟨67322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum906 (mem336 Elkies28.K28Z019.datum906 hm2) ⟨67323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144868

namespace Row144869
local instance : Fact (Nat.Prime 848017) := ⟨Elkies28.K28Z019.datum908.prime⟩
noncomputable def split : SplitData 848017 where
  t0 := Elkies28.K28Z019.datum908.translatedRoot
  t1 := Elkies28.K28Z019.datum909.translatedRoot
  t2 := Elkies28.K28Z019.datum910.translatedRoot
  exponent := Elkies28.K28Z019.datum908.exponent
  root0 := Elkies28.K28Z019.datum908.root
  root1 := Elkies28.K28Z019.datum909.root
  root2 := Elkies28.K28Z019.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67325, by decide⟩ ⟨67326, by decide⟩ ⟨67327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144869) = [(67325, 2), (67326, 2), (67327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum908 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum909 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum910 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum908 (mem336 Elkies28.K28Z019.datum908 hm0) ⟨67325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum909 (mem336 Elkies28.K28Z019.datum909 hm1) ⟨67326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum910 (mem336 Elkies28.K28Z019.datum910 hm2) ⟨67327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144869

namespace Row144870
local instance : Fact (Nat.Prime 848119) := ⟨Elkies28.K28Z019.datum913.prime⟩
noncomputable def split : SplitData 848119 where
  t0 := Elkies28.K28Z019.datum913.translatedRoot
  t1 := Elkies28.K28Z019.datum914.translatedRoot
  t2 := Elkies28.K28Z019.datum915.translatedRoot
  exponent := Elkies28.K28Z019.datum913.exponent
  root0 := Elkies28.K28Z019.datum913.root
  root1 := Elkies28.K28Z019.datum914.root
  root2 := Elkies28.K28Z019.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67330, by decide⟩ ⟨67331, by decide⟩ ⟨67332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144870) = [(67330, 2), (67331, 2), (67332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum913 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum914 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum915 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum913 (mem336 Elkies28.K28Z019.datum913 hm0) ⟨67330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum914 (mem336 Elkies28.K28Z019.datum914 hm1) ⟨67331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum915 (mem336 Elkies28.K28Z019.datum915 hm2) ⟨67332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144870

namespace Row144871
local instance : Fact (Nat.Prime 848149) := ⟨Elkies28.K28Z019.datum918.prime⟩
noncomputable def split : SplitData 848149 where
  t0 := Elkies28.K28Z019.datum918.translatedRoot
  t1 := Elkies28.K28Z019.datum919.translatedRoot
  t2 := Elkies28.K28Z019.datum920.translatedRoot
  exponent := Elkies28.K28Z019.datum918.exponent
  root0 := Elkies28.K28Z019.datum918.root
  root1 := Elkies28.K28Z019.datum919.root
  root2 := Elkies28.K28Z019.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67335, by decide⟩ ⟨67336, by decide⟩ ⟨67337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144871) = [(67335, 2), (67336, 2), (67337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum918 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum919 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum920 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum918 (mem336 Elkies28.K28Z019.datum918 hm0) ⟨67335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum919 (mem336 Elkies28.K28Z019.datum919 hm1) ⟨67336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum920 (mem336 Elkies28.K28Z019.datum920 hm2) ⟨67337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144871

namespace Row144872
local instance : Fact (Nat.Prime 848173) := ⟨Elkies28.K28Z019.datum921.prime⟩
noncomputable def split : SplitData 848173 where
  t0 := Elkies28.K28Z019.datum921.translatedRoot
  t1 := Elkies28.K28Z019.datum922.translatedRoot
  t2 := Elkies28.K28Z019.datum923.translatedRoot
  exponent := Elkies28.K28Z019.datum921.exponent
  root0 := Elkies28.K28Z019.datum921.root
  root1 := Elkies28.K28Z019.datum922.root
  root2 := Elkies28.K28Z019.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67338, by decide⟩ ⟨67339, by decide⟩ ⟨67340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144872) = [(67338, 2), (67339, 2), (67340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum921 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum922 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum923 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum921 (mem336 Elkies28.K28Z019.datum921 hm0) ⟨67338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum922 (mem336 Elkies28.K28Z019.datum922 hm1) ⟨67339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum923 (mem336 Elkies28.K28Z019.datum923 hm2) ⟨67340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144872

namespace Row144873
local instance : Fact (Nat.Prime 848203) := ⟨Elkies28.K28Z019.datum924.prime⟩
noncomputable def split : SplitData 848203 where
  t0 := Elkies28.K28Z019.datum924.translatedRoot
  t1 := Elkies28.K28Z019.datum925.translatedRoot
  t2 := Elkies28.K28Z019.datum926.translatedRoot
  exponent := Elkies28.K28Z019.datum924.exponent
  root0 := Elkies28.K28Z019.datum924.root
  root1 := Elkies28.K28Z019.datum925.root
  root2 := Elkies28.K28Z019.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67341, by decide⟩ ⟨67342, by decide⟩ ⟨67343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144873) = [(67341, 2), (67342, 2), (67343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum924 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum925 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum926 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum924 (mem336 Elkies28.K28Z019.datum924 hm0) ⟨67341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum925 (mem336 Elkies28.K28Z019.datum925 hm1) ⟨67342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum926 (mem336 Elkies28.K28Z019.datum926 hm2) ⟨67343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144873

namespace Row144874
local instance : Fact (Nat.Prime 848383) := ⟨Elkies28.K28Z019.datum935.prime⟩
noncomputable def split : SplitData 848383 where
  t0 := Elkies28.K28Z019.datum935.translatedRoot
  t1 := Elkies28.K28Z019.datum936.translatedRoot
  t2 := Elkies28.K28Z019.datum937.translatedRoot
  exponent := Elkies28.K28Z019.datum935.exponent
  root0 := Elkies28.K28Z019.datum935.root
  root1 := Elkies28.K28Z019.datum936.root
  root2 := Elkies28.K28Z019.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67352, by decide⟩ ⟨67353, by decide⟩ ⟨67354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144874) = [(67352, 2), (67353, 2), (67354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum935 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum936 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum937 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum935 (mem336 Elkies28.K28Z019.datum935 hm0) ⟨67352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum936 (mem336 Elkies28.K28Z019.datum936 hm1) ⟨67353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum937 (mem336 Elkies28.K28Z019.datum937 hm2) ⟨67354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144874

namespace Row144875
local instance : Fact (Nat.Prime 848423) := ⟨Elkies28.K28Z019.datum939.prime⟩
noncomputable def split : SplitData 848423 where
  t0 := Elkies28.K28Z019.datum939.translatedRoot
  t1 := Elkies28.K28Z019.datum940.translatedRoot
  t2 := Elkies28.K28Z019.datum941.translatedRoot
  exponent := Elkies28.K28Z019.datum939.exponent
  root0 := Elkies28.K28Z019.datum939.root
  root1 := Elkies28.K28Z019.datum940.root
  root2 := Elkies28.K28Z019.datum941.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67356, by decide⟩ ⟨67357, by decide⟩ ⟨67358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144875) = [(67356, 2), (67357, 2), (67358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum939 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum940 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum941 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum939 (mem336 Elkies28.K28Z019.datum939 hm0) ⟨67356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum940 (mem336 Elkies28.K28Z019.datum940 hm1) ⟨67357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum941 (mem336 Elkies28.K28Z019.datum941 hm2) ⟨67358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144875

namespace Row144876
local instance : Fact (Nat.Prime 848531) := ⟨Elkies28.K28Z019.datum947.prime⟩
noncomputable def split : SplitData 848531 where
  t0 := Elkies28.K28Z019.datum947.translatedRoot
  t1 := Elkies28.K28Z019.datum948.translatedRoot
  t2 := Elkies28.K28Z019.datum949.translatedRoot
  exponent := Elkies28.K28Z019.datum947.exponent
  root0 := Elkies28.K28Z019.datum947.root
  root1 := Elkies28.K28Z019.datum948.root
  root2 := Elkies28.K28Z019.datum949.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67364, by decide⟩ ⟨67365, by decide⟩ ⟨67366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144876) = [(67364, 2), (67365, 2), (67366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum947 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum948 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum949 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum947 (mem336 Elkies28.K28Z019.datum947 hm0) ⟨67364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum948 (mem336 Elkies28.K28Z019.datum948 hm1) ⟨67365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum949 (mem336 Elkies28.K28Z019.datum949 hm2) ⟨67366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144876

namespace Row144877
local instance : Fact (Nat.Prime 848671) := ⟨Elkies28.K28Z019.datum955.prime⟩
noncomputable def split : SplitData 848671 where
  t0 := Elkies28.K28Z019.datum955.translatedRoot
  t1 := Elkies28.K28Z019.datum956.translatedRoot
  t2 := Elkies28.K28Z019.datum957.translatedRoot
  exponent := Elkies28.K28Z019.datum955.exponent
  root0 := Elkies28.K28Z019.datum955.root
  root1 := Elkies28.K28Z019.datum956.root
  root2 := Elkies28.K28Z019.datum957.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67372, by decide⟩ ⟨67373, by decide⟩ ⟨67374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144877) = [(67372, 2), (67373, 2), (67374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum955 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum956 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum957 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum955 (mem336 Elkies28.K28Z019.datum955 hm0) ⟨67372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum956 (mem336 Elkies28.K28Z019.datum956 hm1) ⟨67373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum957 (mem336 Elkies28.K28Z019.datum957 hm2) ⟨67374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144877

namespace Row144878
local instance : Fact (Nat.Prime 848681) := ⟨Elkies28.K28Z019.datum958.prime⟩
noncomputable def split : SplitData 848681 where
  t0 := Elkies28.K28Z019.datum958.translatedRoot
  t1 := Elkies28.K28Z019.datum959.translatedRoot
  t2 := Elkies28.K28Z019.datum960.translatedRoot
  exponent := Elkies28.K28Z019.datum958.exponent
  root0 := Elkies28.K28Z019.datum958.root
  root1 := Elkies28.K28Z019.datum959.root
  root2 := Elkies28.K28Z019.datum960.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67375, by decide⟩ ⟨67376, by decide⟩ ⟨67377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144878) = [(67375, 2), (67376, 2), (67377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum958 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum959 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum960 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum958 (mem336 Elkies28.K28Z019.datum958 hm0) ⟨67375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum959 (mem336 Elkies28.K28Z019.datum959 hm1) ⟨67376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum960 (mem336 Elkies28.K28Z019.datum960 hm2) ⟨67377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144878

namespace Row144879
local instance : Fact (Nat.Prime 848699) := ⟨Elkies28.K28Z019.datum961.prime⟩
noncomputable def split : SplitData 848699 where
  t0 := Elkies28.K28Z019.datum961.translatedRoot
  t1 := Elkies28.K28Z019.datum962.translatedRoot
  t2 := Elkies28.K28Z019.datum963.translatedRoot
  exponent := Elkies28.K28Z019.datum961.exponent
  root0 := Elkies28.K28Z019.datum961.root
  root1 := Elkies28.K28Z019.datum962.root
  root2 := Elkies28.K28Z019.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67378, by decide⟩ ⟨67379, by decide⟩ ⟨67380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144879) = [(67378, 2), (67379, 2), (67380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum961 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum962 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum963 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum961 (mem336 Elkies28.K28Z019.datum961 hm0) ⟨67378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum962 (mem336 Elkies28.K28Z019.datum962 hm1) ⟨67379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum963 (mem336 Elkies28.K28Z019.datum963 hm2) ⟨67380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144879

namespace Row144880
local instance : Fact (Nat.Prime 848879) := ⟨Elkies28.K28Z019.datum974.prime⟩
noncomputable def split : SplitData 848879 where
  t0 := Elkies28.K28Z019.datum974.translatedRoot
  t1 := Elkies28.K28Z019.datum975.translatedRoot
  t2 := Elkies28.K28Z019.datum976.translatedRoot
  exponent := Elkies28.K28Z019.datum974.exponent
  root0 := Elkies28.K28Z019.datum974.root
  root1 := Elkies28.K28Z019.datum975.root
  root2 := Elkies28.K28Z019.datum976.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67391, by decide⟩ ⟨67392, by decide⟩ ⟨67393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144880) = [(67391, 2), (67392, 2), (67393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum974 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum975 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum976 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum974 (mem336 Elkies28.K28Z019.datum974 hm0) ⟨67391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum975 (mem336 Elkies28.K28Z019.datum975 hm1) ⟨67392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum976 (mem336 Elkies28.K28Z019.datum976 hm2) ⟨67393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144880

namespace Row144881
local instance : Fact (Nat.Prime 848983) := ⟨Elkies28.K28Z019.datum982.prime⟩
noncomputable def split : SplitData 848983 where
  t0 := Elkies28.K28Z019.datum982.translatedRoot
  t1 := Elkies28.K28Z019.datum983.translatedRoot
  t2 := Elkies28.K28Z019.datum984.translatedRoot
  exponent := Elkies28.K28Z019.datum982.exponent
  root0 := Elkies28.K28Z019.datum982.root
  root1 := Elkies28.K28Z019.datum983.root
  root2 := Elkies28.K28Z019.datum984.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67399, by decide⟩ ⟨67400, by decide⟩ ⟨67401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144881) = [(67399, 2), (67400, 2), (67401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum982 ∈ Elkies28.K28C336.rawData := by simp [Elkies28.K28C336.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum983 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum984 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum982 (mem336 Elkies28.K28Z019.datum982 hm0) ⟨67399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum983 (mem337 Elkies28.K28Z019.datum983 hm1) ⟨67400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum984 (mem337 Elkies28.K28Z019.datum984 hm2) ⟨67401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144881

namespace Row144882
local instance : Fact (Nat.Prime 849049) := ⟨Elkies28.K28Z019.datum986.prime⟩
noncomputable def split : SplitData 849049 where
  t0 := Elkies28.K28Z019.datum986.translatedRoot
  t1 := Elkies28.K28Z019.datum987.translatedRoot
  t2 := Elkies28.K28Z019.datum988.translatedRoot
  exponent := Elkies28.K28Z019.datum986.exponent
  root0 := Elkies28.K28Z019.datum986.root
  root1 := Elkies28.K28Z019.datum987.root
  root2 := Elkies28.K28Z019.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67403, by decide⟩ ⟨67404, by decide⟩ ⟨67405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144882) = [(67403, 2), (67404, 2), (67405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum986 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum987 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum988 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum986 (mem337 Elkies28.K28Z019.datum986 hm0) ⟨67403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum987 (mem337 Elkies28.K28Z019.datum987 hm1) ⟨67404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum988 (mem337 Elkies28.K28Z019.datum988 hm2) ⟨67405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144882

namespace Row144883
local instance : Fact (Nat.Prime 849097) := ⟨Elkies28.K28Z019.datum990.prime⟩
noncomputable def split : SplitData 849097 where
  t0 := Elkies28.K28Z019.datum990.translatedRoot
  t1 := Elkies28.K28Z019.datum991.translatedRoot
  t2 := Elkies28.K28Z019.datum992.translatedRoot
  exponent := Elkies28.K28Z019.datum990.exponent
  root0 := Elkies28.K28Z019.datum990.root
  root1 := Elkies28.K28Z019.datum991.root
  root2 := Elkies28.K28Z019.datum992.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67407, by decide⟩ ⟨67408, by decide⟩ ⟨67409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144883) = [(67407, 2), (67408, 2), (67409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum990 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum991 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum992 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum990 (mem337 Elkies28.K28Z019.datum990 hm0) ⟨67407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum991 (mem337 Elkies28.K28Z019.datum991 hm1) ⟨67408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum992 (mem337 Elkies28.K28Z019.datum992 hm2) ⟨67409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144883

namespace Row144884
local instance : Fact (Nat.Prime 849143) := ⟨Elkies28.K28Z019.datum996.prime⟩
noncomputable def split : SplitData 849143 where
  t0 := Elkies28.K28Z019.datum996.translatedRoot
  t1 := Elkies28.K28Z019.datum997.translatedRoot
  t2 := Elkies28.K28Z019.datum998.translatedRoot
  exponent := Elkies28.K28Z019.datum996.exponent
  root0 := Elkies28.K28Z019.datum996.root
  root1 := Elkies28.K28Z019.datum997.root
  root2 := Elkies28.K28Z019.datum998.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67413, by decide⟩ ⟨67414, by decide⟩ ⟨67415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144884) = [(67413, 2), (67414, 2), (67415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum996 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum997 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum998 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z019.datum996 (mem337 Elkies28.K28Z019.datum996 hm0) ⟨67413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum997 (mem337 Elkies28.K28Z019.datum997 hm1) ⟨67414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z019.datum998 (mem337 Elkies28.K28Z019.datum998 hm2) ⟨67415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144884

namespace Row144885
local instance : Fact (Nat.Prime 849203) := ⟨Elkies28.K28Z020.datum002.prime⟩
noncomputable def split : SplitData 849203 where
  t0 := Elkies28.K28Z020.datum002.translatedRoot
  t1 := Elkies28.K28Z020.datum003.translatedRoot
  t2 := Elkies28.K28Z020.datum004.translatedRoot
  exponent := Elkies28.K28Z020.datum002.exponent
  root0 := Elkies28.K28Z020.datum002.root
  root1 := Elkies28.K28Z020.datum003.root
  root2 := Elkies28.K28Z020.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67419, by decide⟩ ⟨67420, by decide⟩ ⟨67421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144885) = [(67419, 2), (67420, 2), (67421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum002 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum003 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum004 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum002 (mem337 Elkies28.K28Z020.datum002 hm0) ⟨67419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum003 (mem337 Elkies28.K28Z020.datum003 hm1) ⟨67420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum004 (mem337 Elkies28.K28Z020.datum004 hm2) ⟨67421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144885

namespace Row144886
local instance : Fact (Nat.Prime 849301) := ⟨Elkies28.K28Z020.datum006.prime⟩
noncomputable def split : SplitData 849301 where
  t0 := Elkies28.K28Z020.datum006.translatedRoot
  t1 := Elkies28.K28Z020.datum007.translatedRoot
  t2 := Elkies28.K28Z020.datum008.translatedRoot
  exponent := Elkies28.K28Z020.datum006.exponent
  root0 := Elkies28.K28Z020.datum006.root
  root1 := Elkies28.K28Z020.datum007.root
  root2 := Elkies28.K28Z020.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67423, by decide⟩ ⟨67424, by decide⟩ ⟨67425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144886) = [(67423, 2), (67424, 2), (67425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum006 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum007 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum008 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum006 (mem337 Elkies28.K28Z020.datum006 hm0) ⟨67423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum007 (mem337 Elkies28.K28Z020.datum007 hm1) ⟨67424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum008 (mem337 Elkies28.K28Z020.datum008 hm2) ⟨67425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144886

namespace Row144887
local instance : Fact (Nat.Prime 849461) := ⟨Elkies28.K28Z020.datum014.prime⟩
noncomputable def split : SplitData 849461 where
  t0 := Elkies28.K28Z020.datum014.translatedRoot
  t1 := Elkies28.K28Z020.datum015.translatedRoot
  t2 := Elkies28.K28Z020.datum016.translatedRoot
  exponent := Elkies28.K28Z020.datum014.exponent
  root0 := Elkies28.K28Z020.datum014.root
  root1 := Elkies28.K28Z020.datum015.root
  root2 := Elkies28.K28Z020.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67431, by decide⟩ ⟨67432, by decide⟩ ⟨67433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144887) = [(67431, 2), (67432, 2), (67433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum014 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum015 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum016 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum014 (mem337 Elkies28.K28Z020.datum014 hm0) ⟨67431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum015 (mem337 Elkies28.K28Z020.datum015 hm1) ⟨67432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum016 (mem337 Elkies28.K28Z020.datum016 hm2) ⟨67433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144887

namespace Row144888
local instance : Fact (Nat.Prime 849593) := ⟨Elkies28.K28Z020.datum020.prime⟩
noncomputable def split : SplitData 849593 where
  t0 := Elkies28.K28Z020.datum020.translatedRoot
  t1 := Elkies28.K28Z020.datum021.translatedRoot
  t2 := Elkies28.K28Z020.datum022.translatedRoot
  exponent := Elkies28.K28Z020.datum020.exponent
  root0 := Elkies28.K28Z020.datum020.root
  root1 := Elkies28.K28Z020.datum021.root
  root2 := Elkies28.K28Z020.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67437, by decide⟩ ⟨67438, by decide⟩ ⟨67439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144888) = [(67437, 2), (67438, 2), (67439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum020 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum021 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum022 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum020 (mem337 Elkies28.K28Z020.datum020 hm0) ⟨67437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum021 (mem337 Elkies28.K28Z020.datum021 hm1) ⟨67438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum022 (mem337 Elkies28.K28Z020.datum022 hm2) ⟨67439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144888

namespace Row144889
local instance : Fact (Nat.Prime 849731) := ⟨Elkies28.K28Z020.datum028.prime⟩
noncomputable def split : SplitData 849731 where
  t0 := Elkies28.K28Z020.datum028.translatedRoot
  t1 := Elkies28.K28Z020.datum029.translatedRoot
  t2 := Elkies28.K28Z020.datum030.translatedRoot
  exponent := Elkies28.K28Z020.datum028.exponent
  root0 := Elkies28.K28Z020.datum028.root
  root1 := Elkies28.K28Z020.datum029.root
  root2 := Elkies28.K28Z020.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67445, by decide⟩ ⟨67446, by decide⟩ ⟨67447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144889) = [(67445, 2), (67446, 2), (67447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum028 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum029 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum030 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum028 (mem337 Elkies28.K28Z020.datum028 hm0) ⟨67445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum029 (mem337 Elkies28.K28Z020.datum029 hm1) ⟨67446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum030 (mem337 Elkies28.K28Z020.datum030 hm2) ⟨67447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144889

namespace Row144890
local instance : Fact (Nat.Prime 850121) := ⟨Elkies28.K28Z020.datum049.prime⟩
noncomputable def split : SplitData 850121 where
  t0 := Elkies28.K28Z020.datum049.translatedRoot
  t1 := Elkies28.K28Z020.datum050.translatedRoot
  t2 := Elkies28.K28Z020.datum051.translatedRoot
  exponent := Elkies28.K28Z020.datum049.exponent
  root0 := Elkies28.K28Z020.datum049.root
  root1 := Elkies28.K28Z020.datum050.root
  root2 := Elkies28.K28Z020.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67466, by decide⟩ ⟨67467, by decide⟩ ⟨67468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144890) = [(67466, 2), (67467, 2), (67468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum049 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum050 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum051 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum049 (mem337 Elkies28.K28Z020.datum049 hm0) ⟨67466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum050 (mem337 Elkies28.K28Z020.datum050 hm1) ⟨67467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum051 (mem337 Elkies28.K28Z020.datum051 hm2) ⟨67468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144890

namespace Row144891
local instance : Fact (Nat.Prime 850243) := ⟨Elkies28.K28Z020.datum056.prime⟩
noncomputable def split : SplitData 850243 where
  t0 := Elkies28.K28Z020.datum056.translatedRoot
  t1 := Elkies28.K28Z020.datum057.translatedRoot
  t2 := Elkies28.K28Z020.datum058.translatedRoot
  exponent := Elkies28.K28Z020.datum056.exponent
  root0 := Elkies28.K28Z020.datum056.root
  root1 := Elkies28.K28Z020.datum057.root
  root2 := Elkies28.K28Z020.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67473, by decide⟩ ⟨67474, by decide⟩ ⟨67475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144891) = [(67473, 2), (67474, 2), (67475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum056 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum057 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum058 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum056 (mem337 Elkies28.K28Z020.datum056 hm0) ⟨67473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum057 (mem337 Elkies28.K28Z020.datum057 hm1) ⟨67474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum058 (mem337 Elkies28.K28Z020.datum058 hm2) ⟨67475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144891

namespace Row144892
local instance : Fact (Nat.Prime 850331) := ⟨Elkies28.K28Z020.datum062.prime⟩
noncomputable def split : SplitData 850331 where
  t0 := Elkies28.K28Z020.datum062.translatedRoot
  t1 := Elkies28.K28Z020.datum063.translatedRoot
  t2 := Elkies28.K28Z020.datum064.translatedRoot
  exponent := Elkies28.K28Z020.datum062.exponent
  root0 := Elkies28.K28Z020.datum062.root
  root1 := Elkies28.K28Z020.datum063.root
  root2 := Elkies28.K28Z020.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67479, by decide⟩ ⟨67480, by decide⟩ ⟨67481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144892) = [(67479, 2), (67480, 2), (67481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum062 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum063 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum064 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum062 (mem337 Elkies28.K28Z020.datum062 hm0) ⟨67479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum063 (mem337 Elkies28.K28Z020.datum063 hm1) ⟨67480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum064 (mem337 Elkies28.K28Z020.datum064 hm2) ⟨67481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144892

namespace Row144893
local instance : Fact (Nat.Prime 850337) := ⟨Elkies28.K28Z020.datum065.prime⟩
noncomputable def split : SplitData 850337 where
  t0 := Elkies28.K28Z020.datum065.translatedRoot
  t1 := Elkies28.K28Z020.datum066.translatedRoot
  t2 := Elkies28.K28Z020.datum067.translatedRoot
  exponent := Elkies28.K28Z020.datum065.exponent
  root0 := Elkies28.K28Z020.datum065.root
  root1 := Elkies28.K28Z020.datum066.root
  root2 := Elkies28.K28Z020.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67482, by decide⟩ ⟨67483, by decide⟩ ⟨67484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144893) = [(67482, 2), (67483, 2), (67484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum065 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum066 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum067 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum065 (mem337 Elkies28.K28Z020.datum065 hm0) ⟨67482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum066 (mem337 Elkies28.K28Z020.datum066 hm1) ⟨67483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum067 (mem337 Elkies28.K28Z020.datum067 hm2) ⟨67484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144893

namespace Row144894
local instance : Fact (Nat.Prime 850571) := ⟨Elkies28.K28Z020.datum076.prime⟩
noncomputable def split : SplitData 850571 where
  t0 := Elkies28.K28Z020.datum076.translatedRoot
  t1 := Elkies28.K28Z020.datum077.translatedRoot
  t2 := Elkies28.K28Z020.datum078.translatedRoot
  exponent := Elkies28.K28Z020.datum076.exponent
  root0 := Elkies28.K28Z020.datum076.root
  root1 := Elkies28.K28Z020.datum077.root
  root2 := Elkies28.K28Z020.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67493, by decide⟩ ⟨67494, by decide⟩ ⟨67495, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144894) = [(67493, 2), (67494, 2), (67495, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum076 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum077 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum078 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum076 (mem337 Elkies28.K28Z020.datum076 hm0) ⟨67493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum077 (mem337 Elkies28.K28Z020.datum077 hm1) ⟨67494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum078 (mem337 Elkies28.K28Z020.datum078 hm2) ⟨67495, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144894

namespace Row144895
local instance : Fact (Nat.Prime 850711) := ⟨Elkies28.K28Z020.datum084.prime⟩
noncomputable def split : SplitData 850711 where
  t0 := Elkies28.K28Z020.datum084.translatedRoot
  t1 := Elkies28.K28Z020.datum085.translatedRoot
  t2 := Elkies28.K28Z020.datum086.translatedRoot
  exponent := Elkies28.K28Z020.datum084.exponent
  root0 := Elkies28.K28Z020.datum084.root
  root1 := Elkies28.K28Z020.datum085.root
  root2 := Elkies28.K28Z020.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67501, by decide⟩ ⟨67502, by decide⟩ ⟨67503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144895) = [(67501, 2), (67502, 2), (67503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum084 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum085 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum086 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum084 (mem337 Elkies28.K28Z020.datum084 hm0) ⟨67501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum085 (mem337 Elkies28.K28Z020.datum085 hm1) ⟨67502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum086 (mem337 Elkies28.K28Z020.datum086 hm2) ⟨67503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144895

namespace Row144896
local instance : Fact (Nat.Prime 850753) := ⟨Elkies28.K28Z020.datum088.prime⟩
noncomputable def split : SplitData 850753 where
  t0 := Elkies28.K28Z020.datum088.translatedRoot
  t1 := Elkies28.K28Z020.datum089.translatedRoot
  t2 := Elkies28.K28Z020.datum090.translatedRoot
  exponent := Elkies28.K28Z020.datum088.exponent
  root0 := Elkies28.K28Z020.datum088.root
  root1 := Elkies28.K28Z020.datum089.root
  root2 := Elkies28.K28Z020.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67505, by decide⟩ ⟨67506, by decide⟩ ⟨67507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144896) = [(67505, 2), (67506, 2), (67507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum088 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum089 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum090 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum088 (mem337 Elkies28.K28Z020.datum088 hm0) ⟨67505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum089 (mem337 Elkies28.K28Z020.datum089 hm1) ⟨67506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum090 (mem337 Elkies28.K28Z020.datum090 hm2) ⟨67507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144896

namespace Row144897
local instance : Fact (Nat.Prime 850853) := ⟨Elkies28.K28Z020.datum093.prime⟩
noncomputable def split : SplitData 850853 where
  t0 := Elkies28.K28Z020.datum093.translatedRoot
  t1 := Elkies28.K28Z020.datum094.translatedRoot
  t2 := Elkies28.K28Z020.datum095.translatedRoot
  exponent := Elkies28.K28Z020.datum093.exponent
  root0 := Elkies28.K28Z020.datum093.root
  root1 := Elkies28.K28Z020.datum094.root
  root2 := Elkies28.K28Z020.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67510, by decide⟩ ⟨67511, by decide⟩ ⟨67512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144897) = [(67510, 2), (67511, 2), (67512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum093 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum094 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum095 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum093 (mem337 Elkies28.K28Z020.datum093 hm0) ⟨67510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum094 (mem337 Elkies28.K28Z020.datum094 hm1) ⟨67511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum095 (mem337 Elkies28.K28Z020.datum095 hm2) ⟨67512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144897

namespace Row144898
local instance : Fact (Nat.Prime 850951) := ⟨Elkies28.K28Z020.datum098.prime⟩
noncomputable def split : SplitData 850951 where
  t0 := Elkies28.K28Z020.datum098.translatedRoot
  t1 := Elkies28.K28Z020.datum099.translatedRoot
  t2 := Elkies28.K28Z020.datum100.translatedRoot
  exponent := Elkies28.K28Z020.datum098.exponent
  root0 := Elkies28.K28Z020.datum098.root
  root1 := Elkies28.K28Z020.datum099.root
  root2 := Elkies28.K28Z020.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67515, by decide⟩ ⟨67516, by decide⟩ ⟨67517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144898) = [(67515, 2), (67516, 2), (67517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum098 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum099 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum100 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum098 (mem337 Elkies28.K28Z020.datum098 hm0) ⟨67515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum099 (mem337 Elkies28.K28Z020.datum099 hm1) ⟨67516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum100 (mem337 Elkies28.K28Z020.datum100 hm2) ⟨67517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144898

namespace Row144899
local instance : Fact (Nat.Prime 851017) := ⟨Elkies28.K28Z020.datum103.prime⟩
noncomputable def split : SplitData 851017 where
  t0 := Elkies28.K28Z020.datum103.translatedRoot
  t1 := Elkies28.K28Z020.datum104.translatedRoot
  t2 := Elkies28.K28Z020.datum105.translatedRoot
  exponent := Elkies28.K28Z020.datum103.exponent
  root0 := Elkies28.K28Z020.datum103.root
  root1 := Elkies28.K28Z020.datum104.root
  root2 := Elkies28.K28Z020.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67520, by decide⟩ ⟨67521, by decide⟩ ⟨67522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144899) = [(67520, 2), (67521, 2), (67522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum103 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum104 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum105 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum103 (mem337 Elkies28.K28Z020.datum103 hm0) ⟨67520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum104 (mem337 Elkies28.K28Z020.datum104 hm1) ⟨67521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum105 (mem337 Elkies28.K28Z020.datum105 hm2) ⟨67522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144899

namespace Row144900
local instance : Fact (Nat.Prime 851041) := ⟨Elkies28.K28Z020.datum107.prime⟩
noncomputable def split : SplitData 851041 where
  t0 := Elkies28.K28Z020.datum107.translatedRoot
  t1 := Elkies28.K28Z020.datum108.translatedRoot
  t2 := Elkies28.K28Z020.datum109.translatedRoot
  exponent := Elkies28.K28Z020.datum107.exponent
  root0 := Elkies28.K28Z020.datum107.root
  root1 := Elkies28.K28Z020.datum108.root
  root2 := Elkies28.K28Z020.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67524, by decide⟩ ⟨67525, by decide⟩ ⟨67526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144900) = [(67524, 2), (67525, 2), (67526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum107 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum108 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum109 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum107 (mem337 Elkies28.K28Z020.datum107 hm0) ⟨67524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum108 (mem337 Elkies28.K28Z020.datum108 hm1) ⟨67525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum109 (mem337 Elkies28.K28Z020.datum109 hm2) ⟨67526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144900

namespace Row144901
local instance : Fact (Nat.Prime 851057) := ⟨Elkies28.K28Z020.datum110.prime⟩
noncomputable def split : SplitData 851057 where
  t0 := Elkies28.K28Z020.datum110.translatedRoot
  t1 := Elkies28.K28Z020.datum111.translatedRoot
  t2 := Elkies28.K28Z020.datum112.translatedRoot
  exponent := Elkies28.K28Z020.datum110.exponent
  root0 := Elkies28.K28Z020.datum110.root
  root1 := Elkies28.K28Z020.datum111.root
  root2 := Elkies28.K28Z020.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67527, by decide⟩ ⟨67528, by decide⟩ ⟨67529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144901) = [(67527, 2), (67528, 2), (67529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum110 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum111 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum112 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum110 (mem337 Elkies28.K28Z020.datum110 hm0) ⟨67527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum111 (mem337 Elkies28.K28Z020.datum111 hm1) ⟨67528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum112 (mem337 Elkies28.K28Z020.datum112 hm2) ⟨67529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144901

namespace Row144902
local instance : Fact (Nat.Prime 851087) := ⟨Elkies28.K28Z020.datum113.prime⟩
noncomputable def split : SplitData 851087 where
  t0 := Elkies28.K28Z020.datum113.translatedRoot
  t1 := Elkies28.K28Z020.datum114.translatedRoot
  t2 := Elkies28.K28Z020.datum115.translatedRoot
  exponent := Elkies28.K28Z020.datum113.exponent
  root0 := Elkies28.K28Z020.datum113.root
  root1 := Elkies28.K28Z020.datum114.root
  root2 := Elkies28.K28Z020.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67530, by decide⟩ ⟨67531, by decide⟩ ⟨67532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144902) = [(67530, 2), (67531, 2), (67532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum113 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum114 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum115 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum113 (mem337 Elkies28.K28Z020.datum113 hm0) ⟨67530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum114 (mem337 Elkies28.K28Z020.datum114 hm1) ⟨67531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum115 (mem337 Elkies28.K28Z020.datum115 hm2) ⟨67532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144902

namespace Row144903
local instance : Fact (Nat.Prime 851117) := ⟨Elkies28.K28Z020.datum118.prime⟩
noncomputable def split : SplitData 851117 where
  t0 := Elkies28.K28Z020.datum118.translatedRoot
  t1 := Elkies28.K28Z020.datum119.translatedRoot
  t2 := Elkies28.K28Z020.datum120.translatedRoot
  exponent := Elkies28.K28Z020.datum118.exponent
  root0 := Elkies28.K28Z020.datum118.root
  root1 := Elkies28.K28Z020.datum119.root
  root2 := Elkies28.K28Z020.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67535, by decide⟩ ⟨67536, by decide⟩ ⟨67537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144903) = [(67535, 2), (67536, 2), (67537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum118 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum119 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum120 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum118 (mem337 Elkies28.K28Z020.datum118 hm0) ⟨67535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum119 (mem337 Elkies28.K28Z020.datum119 hm1) ⟨67536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum120 (mem337 Elkies28.K28Z020.datum120 hm2) ⟨67537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144903

namespace Row144904
local instance : Fact (Nat.Prime 851159) := ⟨Elkies28.K28Z020.datum122.prime⟩
noncomputable def split : SplitData 851159 where
  t0 := Elkies28.K28Z020.datum122.translatedRoot
  t1 := Elkies28.K28Z020.datum123.translatedRoot
  t2 := Elkies28.K28Z020.datum124.translatedRoot
  exponent := Elkies28.K28Z020.datum122.exponent
  root0 := Elkies28.K28Z020.datum122.root
  root1 := Elkies28.K28Z020.datum123.root
  root2 := Elkies28.K28Z020.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67539, by decide⟩ ⟨67540, by decide⟩ ⟨67541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144904) = [(67539, 2), (67540, 2), (67541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum122 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum123 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum124 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum122 (mem337 Elkies28.K28Z020.datum122 hm0) ⟨67539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum123 (mem337 Elkies28.K28Z020.datum123 hm1) ⟨67540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum124 (mem337 Elkies28.K28Z020.datum124 hm2) ⟨67541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144904

namespace Row144905
local instance : Fact (Nat.Prime 851197) := ⟨Elkies28.K28Z020.datum127.prime⟩
noncomputable def split : SplitData 851197 where
  t0 := Elkies28.K28Z020.datum127.translatedRoot
  t1 := Elkies28.K28Z020.datum128.translatedRoot
  t2 := Elkies28.K28Z020.datum129.translatedRoot
  exponent := Elkies28.K28Z020.datum127.exponent
  root0 := Elkies28.K28Z020.datum127.root
  root1 := Elkies28.K28Z020.datum128.root
  root2 := Elkies28.K28Z020.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67544, by decide⟩ ⟨67545, by decide⟩ ⟨67546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144905) = [(67544, 2), (67545, 2), (67546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum127 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum128 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum129 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum127 (mem337 Elkies28.K28Z020.datum127 hm0) ⟨67544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum128 (mem337 Elkies28.K28Z020.datum128 hm1) ⟨67545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum129 (mem337 Elkies28.K28Z020.datum129 hm2) ⟨67546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144905

namespace Row144906
local instance : Fact (Nat.Prime 851393) := ⟨Elkies28.K28Z020.datum138.prime⟩
noncomputable def split : SplitData 851393 where
  t0 := Elkies28.K28Z020.datum138.translatedRoot
  t1 := Elkies28.K28Z020.datum139.translatedRoot
  t2 := Elkies28.K28Z020.datum140.translatedRoot
  exponent := Elkies28.K28Z020.datum138.exponent
  root0 := Elkies28.K28Z020.datum138.root
  root1 := Elkies28.K28Z020.datum139.root
  root2 := Elkies28.K28Z020.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67555, by decide⟩ ⟨67556, by decide⟩ ⟨67557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144906) = [(67555, 2), (67556, 2), (67557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum138 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum139 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum140 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum138 (mem337 Elkies28.K28Z020.datum138 hm0) ⟨67555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum139 (mem337 Elkies28.K28Z020.datum139 hm1) ⟨67556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum140 (mem337 Elkies28.K28Z020.datum140 hm2) ⟨67557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144906

namespace Row144907
local instance : Fact (Nat.Prime 851491) := ⟨Elkies28.K28Z020.datum143.prime⟩
noncomputable def split : SplitData 851491 where
  t0 := Elkies28.K28Z020.datum143.translatedRoot
  t1 := Elkies28.K28Z020.datum144.translatedRoot
  t2 := Elkies28.K28Z020.datum145.translatedRoot
  exponent := Elkies28.K28Z020.datum143.exponent
  root0 := Elkies28.K28Z020.datum143.root
  root1 := Elkies28.K28Z020.datum144.root
  root2 := Elkies28.K28Z020.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67560, by decide⟩ ⟨67561, by decide⟩ ⟨67562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144907) = [(67560, 2), (67561, 2), (67562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum143 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum144 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum145 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum143 (mem337 Elkies28.K28Z020.datum143 hm0) ⟨67560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum144 (mem337 Elkies28.K28Z020.datum144 hm1) ⟨67561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum145 (mem337 Elkies28.K28Z020.datum145 hm2) ⟨67562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144907

namespace Row144908
local instance : Fact (Nat.Prime 851569) := ⟨Elkies28.K28Z020.datum148.prime⟩
noncomputable def split : SplitData 851569 where
  t0 := Elkies28.K28Z020.datum148.translatedRoot
  t1 := Elkies28.K28Z020.datum149.translatedRoot
  t2 := Elkies28.K28Z020.datum150.translatedRoot
  exponent := Elkies28.K28Z020.datum148.exponent
  root0 := Elkies28.K28Z020.datum148.root
  root1 := Elkies28.K28Z020.datum149.root
  root2 := Elkies28.K28Z020.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67565, by decide⟩ ⟨67566, by decide⟩ ⟨67567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144908) = [(67565, 2), (67566, 2), (67567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum148 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum149 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum150 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum148 (mem337 Elkies28.K28Z020.datum148 hm0) ⟨67565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum149 (mem337 Elkies28.K28Z020.datum149 hm1) ⟨67566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum150 (mem337 Elkies28.K28Z020.datum150 hm2) ⟨67567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144908

namespace Row144909
local instance : Fact (Nat.Prime 851573) := ⟨Elkies28.K28Z020.datum151.prime⟩
noncomputable def split : SplitData 851573 where
  t0 := Elkies28.K28Z020.datum151.translatedRoot
  t1 := Elkies28.K28Z020.datum152.translatedRoot
  t2 := Elkies28.K28Z020.datum153.translatedRoot
  exponent := Elkies28.K28Z020.datum151.exponent
  root0 := Elkies28.K28Z020.datum151.root
  root1 := Elkies28.K28Z020.datum152.root
  root2 := Elkies28.K28Z020.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67568, by decide⟩ ⟨67569, by decide⟩ ⟨67570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144909) = [(67568, 2), (67569, 2), (67570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum151 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum152 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum153 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum151 (mem337 Elkies28.K28Z020.datum151 hm0) ⟨67568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum152 (mem337 Elkies28.K28Z020.datum152 hm1) ⟨67569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum153 (mem337 Elkies28.K28Z020.datum153 hm2) ⟨67570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144909

namespace Row144910
local instance : Fact (Nat.Prime 851633) := ⟨Elkies28.K28Z020.datum156.prime⟩
noncomputable def split : SplitData 851633 where
  t0 := Elkies28.K28Z020.datum156.translatedRoot
  t1 := Elkies28.K28Z020.datum157.translatedRoot
  t2 := Elkies28.K28Z020.datum158.translatedRoot
  exponent := Elkies28.K28Z020.datum156.exponent
  root0 := Elkies28.K28Z020.datum156.root
  root1 := Elkies28.K28Z020.datum157.root
  root2 := Elkies28.K28Z020.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67573, by decide⟩ ⟨67574, by decide⟩ ⟨67575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144910) = [(67573, 2), (67574, 2), (67575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum156 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum157 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum158 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum156 (mem337 Elkies28.K28Z020.datum156 hm0) ⟨67573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum157 (mem337 Elkies28.K28Z020.datum157 hm1) ⟨67574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum158 (mem337 Elkies28.K28Z020.datum158 hm2) ⟨67575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144910

namespace Row144911
local instance : Fact (Nat.Prime 851639) := ⟨Elkies28.K28Z020.datum159.prime⟩
noncomputable def split : SplitData 851639 where
  t0 := Elkies28.K28Z020.datum159.translatedRoot
  t1 := Elkies28.K28Z020.datum160.translatedRoot
  t2 := Elkies28.K28Z020.datum161.translatedRoot
  exponent := Elkies28.K28Z020.datum159.exponent
  root0 := Elkies28.K28Z020.datum159.root
  root1 := Elkies28.K28Z020.datum160.root
  root2 := Elkies28.K28Z020.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67576, by decide⟩ ⟨67577, by decide⟩ ⟨67578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144911) = [(67576, 2), (67577, 2), (67578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum159 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum160 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum161 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum159 (mem337 Elkies28.K28Z020.datum159 hm0) ⟨67576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum160 (mem337 Elkies28.K28Z020.datum160 hm1) ⟨67577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum161 (mem337 Elkies28.K28Z020.datum161 hm2) ⟨67578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144911

namespace Row144912
local instance : Fact (Nat.Prime 851677) := ⟨Elkies28.K28Z020.datum164.prime⟩
noncomputable def split : SplitData 851677 where
  t0 := Elkies28.K28Z020.datum164.translatedRoot
  t1 := Elkies28.K28Z020.datum165.translatedRoot
  t2 := Elkies28.K28Z020.datum166.translatedRoot
  exponent := Elkies28.K28Z020.datum164.exponent
  root0 := Elkies28.K28Z020.datum164.root
  root1 := Elkies28.K28Z020.datum165.root
  root2 := Elkies28.K28Z020.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67581, by decide⟩ ⟨67582, by decide⟩ ⟨67583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144912) = [(67581, 2), (67582, 2), (67583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum164 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum165 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum166 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum164 (mem337 Elkies28.K28Z020.datum164 hm0) ⟨67581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum165 (mem337 Elkies28.K28Z020.datum165 hm1) ⟨67582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum166 (mem337 Elkies28.K28Z020.datum166 hm2) ⟨67583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144912

namespace Row144913
local instance : Fact (Nat.Prime 851723) := ⟨Elkies28.K28Z020.datum167.prime⟩
noncomputable def split : SplitData 851723 where
  t0 := Elkies28.K28Z020.datum167.translatedRoot
  t1 := Elkies28.K28Z020.datum168.translatedRoot
  t2 := Elkies28.K28Z020.datum169.translatedRoot
  exponent := Elkies28.K28Z020.datum167.exponent
  root0 := Elkies28.K28Z020.datum167.root
  root1 := Elkies28.K28Z020.datum168.root
  root2 := Elkies28.K28Z020.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67584, by decide⟩ ⟨67585, by decide⟩ ⟨67586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144913) = [(67584, 2), (67585, 2), (67586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum167 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum168 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum169 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum167 (mem337 Elkies28.K28Z020.datum167 hm0) ⟨67584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum168 (mem337 Elkies28.K28Z020.datum168 hm1) ⟨67585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum169 (mem337 Elkies28.K28Z020.datum169 hm2) ⟨67586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144913

namespace Row144914
local instance : Fact (Nat.Prime 851803) := ⟨Elkies28.K28Z020.datum172.prime⟩
noncomputable def split : SplitData 851803 where
  t0 := Elkies28.K28Z020.datum172.translatedRoot
  t1 := Elkies28.K28Z020.datum173.translatedRoot
  t2 := Elkies28.K28Z020.datum174.translatedRoot
  exponent := Elkies28.K28Z020.datum172.exponent
  root0 := Elkies28.K28Z020.datum172.root
  root1 := Elkies28.K28Z020.datum173.root
  root2 := Elkies28.K28Z020.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67589, by decide⟩ ⟨67590, by decide⟩ ⟨67591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144914) = [(67589, 2), (67590, 2), (67591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum172 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum173 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum174 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum172 (mem337 Elkies28.K28Z020.datum172 hm0) ⟨67589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum173 (mem337 Elkies28.K28Z020.datum173 hm1) ⟨67590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum174 (mem337 Elkies28.K28Z020.datum174 hm2) ⟨67591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144914

namespace Row144915
local instance : Fact (Nat.Prime 851821) := ⟨Elkies28.K28Z020.datum176.prime⟩
noncomputable def split : SplitData 851821 where
  t0 := Elkies28.K28Z020.datum176.translatedRoot
  t1 := Elkies28.K28Z020.datum177.translatedRoot
  t2 := Elkies28.K28Z020.datum178.translatedRoot
  exponent := Elkies28.K28Z020.datum176.exponent
  root0 := Elkies28.K28Z020.datum176.root
  root1 := Elkies28.K28Z020.datum177.root
  root2 := Elkies28.K28Z020.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67593, by decide⟩ ⟨67594, by decide⟩ ⟨67595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144915) = [(67593, 2), (67594, 2), (67595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum176 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum177 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum178 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum176 (mem337 Elkies28.K28Z020.datum176 hm0) ⟨67593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum177 (mem337 Elkies28.K28Z020.datum177 hm1) ⟨67594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum178 (mem337 Elkies28.K28Z020.datum178 hm2) ⟨67595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144915

namespace Row144916
local instance : Fact (Nat.Prime 851843) := ⟨Elkies28.K28Z020.datum180.prime⟩
noncomputable def split : SplitData 851843 where
  t0 := Elkies28.K28Z020.datum180.translatedRoot
  t1 := Elkies28.K28Z020.datum181.translatedRoot
  t2 := Elkies28.K28Z020.datum182.translatedRoot
  exponent := Elkies28.K28Z020.datum180.exponent
  root0 := Elkies28.K28Z020.datum180.root
  root1 := Elkies28.K28Z020.datum181.root
  root2 := Elkies28.K28Z020.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67597, by decide⟩ ⟨67598, by decide⟩ ⟨67599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144916) = [(67597, 2), (67598, 2), (67599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum180 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum181 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum182 ∈ Elkies28.K28C337.rawData := by simp [Elkies28.K28C337.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum180 (mem337 Elkies28.K28Z020.datum180 hm0) ⟨67597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum181 (mem337 Elkies28.K28Z020.datum181 hm1) ⟨67598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum182 (mem337 Elkies28.K28Z020.datum182 hm2) ⟨67599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144916

namespace Row144917
local instance : Fact (Nat.Prime 851891) := ⟨Elkies28.K28Z020.datum184.prime⟩
noncomputable def split : SplitData 851891 where
  t0 := Elkies28.K28Z020.datum184.translatedRoot
  t1 := Elkies28.K28Z020.datum185.translatedRoot
  t2 := Elkies28.K28Z020.datum186.translatedRoot
  exponent := Elkies28.K28Z020.datum184.exponent
  root0 := Elkies28.K28Z020.datum184.root
  root1 := Elkies28.K28Z020.datum185.root
  root2 := Elkies28.K28Z020.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67601, by decide⟩ ⟨67602, by decide⟩ ⟨67603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144917) = [(67601, 2), (67602, 2), (67603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum184 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum185 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum186 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum184 (mem338 Elkies28.K28Z020.datum184 hm0) ⟨67601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum185 (mem338 Elkies28.K28Z020.datum185 hm1) ⟨67602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum186 (mem338 Elkies28.K28Z020.datum186 hm2) ⟨67603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144917

namespace Row144918
local instance : Fact (Nat.Prime 852143) := ⟨Elkies28.K28Z020.datum194.prime⟩
noncomputable def split : SplitData 852143 where
  t0 := Elkies28.K28Z020.datum194.translatedRoot
  t1 := Elkies28.K28Z020.datum195.translatedRoot
  t2 := Elkies28.K28Z020.datum196.translatedRoot
  exponent := Elkies28.K28Z020.datum194.exponent
  root0 := Elkies28.K28Z020.datum194.root
  root1 := Elkies28.K28Z020.datum195.root
  root2 := Elkies28.K28Z020.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67611, by decide⟩ ⟨67612, by decide⟩ ⟨67613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144918) = [(67611, 2), (67612, 2), (67613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum194 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum195 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum196 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum194 (mem338 Elkies28.K28Z020.datum194 hm0) ⟨67611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum195 (mem338 Elkies28.K28Z020.datum195 hm1) ⟨67612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum196 (mem338 Elkies28.K28Z020.datum196 hm2) ⟨67613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144918

namespace Row144919
local instance : Fact (Nat.Prime 852149) := ⟨Elkies28.K28Z020.datum197.prime⟩
noncomputable def split : SplitData 852149 where
  t0 := Elkies28.K28Z020.datum197.translatedRoot
  t1 := Elkies28.K28Z020.datum198.translatedRoot
  t2 := Elkies28.K28Z020.datum199.translatedRoot
  exponent := Elkies28.K28Z020.datum197.exponent
  root0 := Elkies28.K28Z020.datum197.root
  root1 := Elkies28.K28Z020.datum198.root
  root2 := Elkies28.K28Z020.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67614, by decide⟩ ⟨67615, by decide⟩ ⟨67616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144919) = [(67614, 2), (67615, 2), (67616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum197 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum198 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum199 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum197 (mem338 Elkies28.K28Z020.datum197 hm0) ⟨67614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum198 (mem338 Elkies28.K28Z020.datum198 hm1) ⟨67615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum199 (mem338 Elkies28.K28Z020.datum199 hm2) ⟨67616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144919

namespace Row144920
local instance : Fact (Nat.Prime 852191) := ⟨Elkies28.K28Z020.datum201.prime⟩
noncomputable def split : SplitData 852191 where
  t0 := Elkies28.K28Z020.datum201.translatedRoot
  t1 := Elkies28.K28Z020.datum202.translatedRoot
  t2 := Elkies28.K28Z020.datum203.translatedRoot
  exponent := Elkies28.K28Z020.datum201.exponent
  root0 := Elkies28.K28Z020.datum201.root
  root1 := Elkies28.K28Z020.datum202.root
  root2 := Elkies28.K28Z020.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67618, by decide⟩ ⟨67619, by decide⟩ ⟨67620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144920) = [(67618, 2), (67619, 2), (67620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum201 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum202 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum203 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum201 (mem338 Elkies28.K28Z020.datum201 hm0) ⟨67618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum202 (mem338 Elkies28.K28Z020.datum202 hm1) ⟨67619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum203 (mem338 Elkies28.K28Z020.datum203 hm2) ⟨67620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144920

namespace Row144921
local instance : Fact (Nat.Prime 852197) := ⟨Elkies28.K28Z020.datum204.prime⟩
noncomputable def split : SplitData 852197 where
  t0 := Elkies28.K28Z020.datum204.translatedRoot
  t1 := Elkies28.K28Z020.datum205.translatedRoot
  t2 := Elkies28.K28Z020.datum206.translatedRoot
  exponent := Elkies28.K28Z020.datum204.exponent
  root0 := Elkies28.K28Z020.datum204.root
  root1 := Elkies28.K28Z020.datum205.root
  root2 := Elkies28.K28Z020.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67621, by decide⟩ ⟨67622, by decide⟩ ⟨67623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144921) = [(67621, 2), (67622, 2), (67623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum204 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum205 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum206 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum204 (mem338 Elkies28.K28Z020.datum204 hm0) ⟨67621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum205 (mem338 Elkies28.K28Z020.datum205 hm1) ⟨67622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum206 (mem338 Elkies28.K28Z020.datum206 hm2) ⟨67623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144921

namespace Row144922
local instance : Fact (Nat.Prime 852233) := ⟨Elkies28.K28Z020.datum209.prime⟩
noncomputable def split : SplitData 852233 where
  t0 := Elkies28.K28Z020.datum209.translatedRoot
  t1 := Elkies28.K28Z020.datum210.translatedRoot
  t2 := Elkies28.K28Z020.datum211.translatedRoot
  exponent := Elkies28.K28Z020.datum209.exponent
  root0 := Elkies28.K28Z020.datum209.root
  root1 := Elkies28.K28Z020.datum210.root
  root2 := Elkies28.K28Z020.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67626, by decide⟩ ⟨67627, by decide⟩ ⟨67628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144922) = [(67626, 2), (67627, 2), (67628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum209 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum210 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum211 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum209 (mem338 Elkies28.K28Z020.datum209 hm0) ⟨67626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum210 (mem338 Elkies28.K28Z020.datum210 hm1) ⟨67627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum211 (mem338 Elkies28.K28Z020.datum211 hm2) ⟨67628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144922

namespace Row144923
local instance : Fact (Nat.Prime 852287) := ⟨Elkies28.K28Z020.datum214.prime⟩
noncomputable def split : SplitData 852287 where
  t0 := Elkies28.K28Z020.datum214.translatedRoot
  t1 := Elkies28.K28Z020.datum215.translatedRoot
  t2 := Elkies28.K28Z020.datum216.translatedRoot
  exponent := Elkies28.K28Z020.datum214.exponent
  root0 := Elkies28.K28Z020.datum214.root
  root1 := Elkies28.K28Z020.datum215.root
  root2 := Elkies28.K28Z020.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67631, by decide⟩ ⟨67632, by decide⟩ ⟨67633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144923) = [(67631, 2), (67632, 2), (67633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum214 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum215 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum216 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum214 (mem338 Elkies28.K28Z020.datum214 hm0) ⟨67631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum215 (mem338 Elkies28.K28Z020.datum215 hm1) ⟨67632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum216 (mem338 Elkies28.K28Z020.datum216 hm2) ⟨67633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144923

namespace Row144924
local instance : Fact (Nat.Prime 852409) := ⟨Elkies28.K28Z020.datum221.prime⟩
noncomputable def split : SplitData 852409 where
  t0 := Elkies28.K28Z020.datum221.translatedRoot
  t1 := Elkies28.K28Z020.datum222.translatedRoot
  t2 := Elkies28.K28Z020.datum223.translatedRoot
  exponent := Elkies28.K28Z020.datum221.exponent
  root0 := Elkies28.K28Z020.datum221.root
  root1 := Elkies28.K28Z020.datum222.root
  root2 := Elkies28.K28Z020.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67638, by decide⟩ ⟨67639, by decide⟩ ⟨67640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144924) = [(67638, 2), (67639, 2), (67640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum221 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum222 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum223 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum221 (mem338 Elkies28.K28Z020.datum221 hm0) ⟨67638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum222 (mem338 Elkies28.K28Z020.datum222 hm1) ⟨67639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum223 (mem338 Elkies28.K28Z020.datum223 hm2) ⟨67640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144924

namespace Row144925
local instance : Fact (Nat.Prime 852569) := ⟨Elkies28.K28Z020.datum227.prime⟩
noncomputable def split : SplitData 852569 where
  t0 := Elkies28.K28Z020.datum227.translatedRoot
  t1 := Elkies28.K28Z020.datum228.translatedRoot
  t2 := Elkies28.K28Z020.datum229.translatedRoot
  exponent := Elkies28.K28Z020.datum227.exponent
  root0 := Elkies28.K28Z020.datum227.root
  root1 := Elkies28.K28Z020.datum228.root
  root2 := Elkies28.K28Z020.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67644, by decide⟩ ⟨67645, by decide⟩ ⟨67646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144925) = [(67644, 2), (67645, 2), (67646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum227 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum228 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum229 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum227 (mem338 Elkies28.K28Z020.datum227 hm0) ⟨67644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum228 (mem338 Elkies28.K28Z020.datum228 hm1) ⟨67645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum229 (mem338 Elkies28.K28Z020.datum229 hm2) ⟨67646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144925

namespace Row144926
local instance : Fact (Nat.Prime 852581) := ⟨Elkies28.K28Z020.datum230.prime⟩
noncomputable def split : SplitData 852581 where
  t0 := Elkies28.K28Z020.datum230.translatedRoot
  t1 := Elkies28.K28Z020.datum231.translatedRoot
  t2 := Elkies28.K28Z020.datum232.translatedRoot
  exponent := Elkies28.K28Z020.datum230.exponent
  root0 := Elkies28.K28Z020.datum230.root
  root1 := Elkies28.K28Z020.datum231.root
  root2 := Elkies28.K28Z020.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67647, by decide⟩ ⟨67648, by decide⟩ ⟨67649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144926) = [(67647, 2), (67648, 2), (67649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum230 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum231 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum232 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum230 (mem338 Elkies28.K28Z020.datum230 hm0) ⟨67647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum231 (mem338 Elkies28.K28Z020.datum231 hm1) ⟨67648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum232 (mem338 Elkies28.K28Z020.datum232 hm2) ⟨67649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144926

namespace Row144927
local instance : Fact (Nat.Prime 852769) := ⟨Elkies28.K28Z020.datum240.prime⟩
noncomputable def split : SplitData 852769 where
  t0 := Elkies28.K28Z020.datum240.translatedRoot
  t1 := Elkies28.K28Z020.datum241.translatedRoot
  t2 := Elkies28.K28Z020.datum242.translatedRoot
  exponent := Elkies28.K28Z020.datum240.exponent
  root0 := Elkies28.K28Z020.datum240.root
  root1 := Elkies28.K28Z020.datum241.root
  root2 := Elkies28.K28Z020.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67657, by decide⟩ ⟨67658, by decide⟩ ⟨67659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144927) = [(67657, 2), (67658, 2), (67659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum240 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum241 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum242 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum240 (mem338 Elkies28.K28Z020.datum240 hm0) ⟨67657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum241 (mem338 Elkies28.K28Z020.datum241 hm1) ⟨67658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum242 (mem338 Elkies28.K28Z020.datum242 hm2) ⟨67659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144927

namespace Row144928
local instance : Fact (Nat.Prime 852847) := ⟨Elkies28.K28Z020.datum244.prime⟩
noncomputable def split : SplitData 852847 where
  t0 := Elkies28.K28Z020.datum244.translatedRoot
  t1 := Elkies28.K28Z020.datum245.translatedRoot
  t2 := Elkies28.K28Z020.datum246.translatedRoot
  exponent := Elkies28.K28Z020.datum244.exponent
  root0 := Elkies28.K28Z020.datum244.root
  root1 := Elkies28.K28Z020.datum245.root
  root2 := Elkies28.K28Z020.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67661, by decide⟩ ⟨67662, by decide⟩ ⟨67663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144928) = [(67661, 2), (67662, 2), (67663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum244 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum245 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum246 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum244 (mem338 Elkies28.K28Z020.datum244 hm0) ⟨67661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum245 (mem338 Elkies28.K28Z020.datum245 hm1) ⟨67662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum246 (mem338 Elkies28.K28Z020.datum246 hm2) ⟨67663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144928

namespace Row144929
local instance : Fact (Nat.Prime 852851) := ⟨Elkies28.K28Z020.datum247.prime⟩
noncomputable def split : SplitData 852851 where
  t0 := Elkies28.K28Z020.datum247.translatedRoot
  t1 := Elkies28.K28Z020.datum248.translatedRoot
  t2 := Elkies28.K28Z020.datum249.translatedRoot
  exponent := Elkies28.K28Z020.datum247.exponent
  root0 := Elkies28.K28Z020.datum247.root
  root1 := Elkies28.K28Z020.datum248.root
  root2 := Elkies28.K28Z020.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67664, by decide⟩ ⟨67665, by decide⟩ ⟨67666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144929) = [(67664, 2), (67665, 2), (67666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum247 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum248 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum249 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum247 (mem338 Elkies28.K28Z020.datum247 hm0) ⟨67664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum248 (mem338 Elkies28.K28Z020.datum248 hm1) ⟨67665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum249 (mem338 Elkies28.K28Z020.datum249 hm2) ⟨67666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144929

namespace Row144930
local instance : Fact (Nat.Prime 852871) := ⟨Elkies28.K28Z020.datum250.prime⟩
noncomputable def split : SplitData 852871 where
  t0 := Elkies28.K28Z020.datum250.translatedRoot
  t1 := Elkies28.K28Z020.datum251.translatedRoot
  t2 := Elkies28.K28Z020.datum252.translatedRoot
  exponent := Elkies28.K28Z020.datum250.exponent
  root0 := Elkies28.K28Z020.datum250.root
  root1 := Elkies28.K28Z020.datum251.root
  root2 := Elkies28.K28Z020.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67667, by decide⟩ ⟨67668, by decide⟩ ⟨67669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144930) = [(67667, 2), (67668, 2), (67669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum250 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum251 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum252 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum250 (mem338 Elkies28.K28Z020.datum250 hm0) ⟨67667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum251 (mem338 Elkies28.K28Z020.datum251 hm1) ⟨67668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum252 (mem338 Elkies28.K28Z020.datum252 hm2) ⟨67669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144930

namespace Row144931
local instance : Fact (Nat.Prime 852997) := ⟨Elkies28.K28Z020.datum259.prime⟩
noncomputable def split : SplitData 852997 where
  t0 := Elkies28.K28Z020.datum259.translatedRoot
  t1 := Elkies28.K28Z020.datum260.translatedRoot
  t2 := Elkies28.K28Z020.datum261.translatedRoot
  exponent := Elkies28.K28Z020.datum259.exponent
  root0 := Elkies28.K28Z020.datum259.root
  root1 := Elkies28.K28Z020.datum260.root
  root2 := Elkies28.K28Z020.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67676, by decide⟩ ⟨67677, by decide⟩ ⟨67678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144931) = [(67676, 2), (67677, 2), (67678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum259 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum260 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum261 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum259 (mem338 Elkies28.K28Z020.datum259 hm0) ⟨67676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum260 (mem338 Elkies28.K28Z020.datum260 hm1) ⟨67677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum261 (mem338 Elkies28.K28Z020.datum261 hm2) ⟨67678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144931

namespace Row144932
local instance : Fact (Nat.Prime 853031) := ⟨Elkies28.K28Z020.datum262.prime⟩
noncomputable def split : SplitData 853031 where
  t0 := Elkies28.K28Z020.datum262.translatedRoot
  t1 := Elkies28.K28Z020.datum263.translatedRoot
  t2 := Elkies28.K28Z020.datum264.translatedRoot
  exponent := Elkies28.K28Z020.datum262.exponent
  root0 := Elkies28.K28Z020.datum262.root
  root1 := Elkies28.K28Z020.datum263.root
  root2 := Elkies28.K28Z020.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67679, by decide⟩ ⟨67680, by decide⟩ ⟨67681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144932) = [(67679, 2), (67680, 2), (67681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum262 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum263 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum264 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum262 (mem338 Elkies28.K28Z020.datum262 hm0) ⟨67679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum263 (mem338 Elkies28.K28Z020.datum263 hm1) ⟨67680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum264 (mem338 Elkies28.K28Z020.datum264 hm2) ⟨67681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144932

namespace Row144933
local instance : Fact (Nat.Prime 853319) := ⟨Elkies28.K28Z020.datum274.prime⟩
noncomputable def split : SplitData 853319 where
  t0 := Elkies28.K28Z020.datum274.translatedRoot
  t1 := Elkies28.K28Z020.datum275.translatedRoot
  t2 := Elkies28.K28Z020.datum276.translatedRoot
  exponent := Elkies28.K28Z020.datum274.exponent
  root0 := Elkies28.K28Z020.datum274.root
  root1 := Elkies28.K28Z020.datum275.root
  root2 := Elkies28.K28Z020.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67691, by decide⟩ ⟨67692, by decide⟩ ⟨67693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144933) = [(67691, 2), (67692, 2), (67693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum274 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum275 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum276 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum274 (mem338 Elkies28.K28Z020.datum274 hm0) ⟨67691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum275 (mem338 Elkies28.K28Z020.datum275 hm1) ⟨67692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum276 (mem338 Elkies28.K28Z020.datum276 hm2) ⟨67693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144933

namespace Row144934
local instance : Fact (Nat.Prime 853547) := ⟨Elkies28.K28Z020.datum282.prime⟩
noncomputable def split : SplitData 853547 where
  t0 := Elkies28.K28Z020.datum282.translatedRoot
  t1 := Elkies28.K28Z020.datum283.translatedRoot
  t2 := Elkies28.K28Z020.datum284.translatedRoot
  exponent := Elkies28.K28Z020.datum282.exponent
  root0 := Elkies28.K28Z020.datum282.root
  root1 := Elkies28.K28Z020.datum283.root
  root2 := Elkies28.K28Z020.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67699, by decide⟩ ⟨67700, by decide⟩ ⟨67701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144934) = [(67699, 2), (67700, 2), (67701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum282 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum283 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum284 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum282 (mem338 Elkies28.K28Z020.datum282 hm0) ⟨67699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum283 (mem338 Elkies28.K28Z020.datum283 hm1) ⟨67700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum284 (mem338 Elkies28.K28Z020.datum284 hm2) ⟨67701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144934

namespace Row144935
local instance : Fact (Nat.Prime 853637) := ⟨Elkies28.K28Z020.datum286.prime⟩
noncomputable def split : SplitData 853637 where
  t0 := Elkies28.K28Z020.datum286.translatedRoot
  t1 := Elkies28.K28Z020.datum287.translatedRoot
  t2 := Elkies28.K28Z020.datum288.translatedRoot
  exponent := Elkies28.K28Z020.datum286.exponent
  root0 := Elkies28.K28Z020.datum286.root
  root1 := Elkies28.K28Z020.datum287.root
  root2 := Elkies28.K28Z020.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67703, by decide⟩ ⟨67704, by decide⟩ ⟨67705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144935) = [(67703, 2), (67704, 2), (67705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum286 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum287 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum288 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum286 (mem338 Elkies28.K28Z020.datum286 hm0) ⟨67703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum287 (mem338 Elkies28.K28Z020.datum287 hm1) ⟨67704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum288 (mem338 Elkies28.K28Z020.datum288 hm2) ⟨67705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144935

namespace Row144936
local instance : Fact (Nat.Prime 853739) := ⟨Elkies28.K28Z020.datum292.prime⟩
noncomputable def split : SplitData 853739 where
  t0 := Elkies28.K28Z020.datum292.translatedRoot
  t1 := Elkies28.K28Z020.datum293.translatedRoot
  t2 := Elkies28.K28Z020.datum294.translatedRoot
  exponent := Elkies28.K28Z020.datum292.exponent
  root0 := Elkies28.K28Z020.datum292.root
  root1 := Elkies28.K28Z020.datum293.root
  root2 := Elkies28.K28Z020.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67709, by decide⟩ ⟨67710, by decide⟩ ⟨67711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144936) = [(67709, 2), (67710, 2), (67711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum292 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum293 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum294 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum292 (mem338 Elkies28.K28Z020.datum292 hm0) ⟨67709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum293 (mem338 Elkies28.K28Z020.datum293 hm1) ⟨67710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum294 (mem338 Elkies28.K28Z020.datum294 hm2) ⟨67711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144936

namespace Row144937
local instance : Fact (Nat.Prime 853901) := ⟨Elkies28.K28Z020.datum302.prime⟩
noncomputable def split : SplitData 853901 where
  t0 := Elkies28.K28Z020.datum302.translatedRoot
  t1 := Elkies28.K28Z020.datum303.translatedRoot
  t2 := Elkies28.K28Z020.datum304.translatedRoot
  exponent := Elkies28.K28Z020.datum302.exponent
  root0 := Elkies28.K28Z020.datum302.root
  root1 := Elkies28.K28Z020.datum303.root
  root2 := Elkies28.K28Z020.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67719, by decide⟩ ⟨67720, by decide⟩ ⟨67721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144937) = [(67719, 2), (67720, 2), (67721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum302 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum303 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum304 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum302 (mem338 Elkies28.K28Z020.datum302 hm0) ⟨67719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum303 (mem338 Elkies28.K28Z020.datum303 hm1) ⟨67720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum304 (mem338 Elkies28.K28Z020.datum304 hm2) ⟨67721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144937

namespace Row144938
local instance : Fact (Nat.Prime 853903) := ⟨Elkies28.K28Z020.datum305.prime⟩
noncomputable def split : SplitData 853903 where
  t0 := Elkies28.K28Z020.datum305.translatedRoot
  t1 := Elkies28.K28Z020.datum306.translatedRoot
  t2 := Elkies28.K28Z020.datum307.translatedRoot
  exponent := Elkies28.K28Z020.datum305.exponent
  root0 := Elkies28.K28Z020.datum305.root
  root1 := Elkies28.K28Z020.datum306.root
  root2 := Elkies28.K28Z020.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67722, by decide⟩ ⟨67723, by decide⟩ ⟨67724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144938) = [(67722, 2), (67723, 2), (67724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum305 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum306 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum307 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum305 (mem338 Elkies28.K28Z020.datum305 hm0) ⟨67722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum306 (mem338 Elkies28.K28Z020.datum306 hm1) ⟨67723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum307 (mem338 Elkies28.K28Z020.datum307 hm2) ⟨67724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144938

namespace Row144939
local instance : Fact (Nat.Prime 854053) := ⟨Elkies28.K28Z020.datum313.prime⟩
noncomputable def split : SplitData 854053 where
  t0 := Elkies28.K28Z020.datum313.translatedRoot
  t1 := Elkies28.K28Z020.datum314.translatedRoot
  t2 := Elkies28.K28Z020.datum315.translatedRoot
  exponent := Elkies28.K28Z020.datum313.exponent
  root0 := Elkies28.K28Z020.datum313.root
  root1 := Elkies28.K28Z020.datum314.root
  root2 := Elkies28.K28Z020.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67730, by decide⟩ ⟨67731, by decide⟩ ⟨67732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144939) = [(67730, 2), (67731, 2), (67732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum313 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum314 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum315 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum313 (mem338 Elkies28.K28Z020.datum313 hm0) ⟨67730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum314 (mem338 Elkies28.K28Z020.datum314 hm1) ⟨67731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum315 (mem338 Elkies28.K28Z020.datum315 hm2) ⟨67732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144939

namespace Row144940
local instance : Fact (Nat.Prime 854089) := ⟨Elkies28.K28Z020.datum317.prime⟩
noncomputable def split : SplitData 854089 where
  t0 := Elkies28.K28Z020.datum317.translatedRoot
  t1 := Elkies28.K28Z020.datum318.translatedRoot
  t2 := Elkies28.K28Z020.datum319.translatedRoot
  exponent := Elkies28.K28Z020.datum317.exponent
  root0 := Elkies28.K28Z020.datum317.root
  root1 := Elkies28.K28Z020.datum318.root
  root2 := Elkies28.K28Z020.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67734, by decide⟩ ⟨67735, by decide⟩ ⟨67736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144940) = [(67734, 2), (67735, 2), (67736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum317 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum318 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum319 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum317 (mem338 Elkies28.K28Z020.datum317 hm0) ⟨67734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum318 (mem338 Elkies28.K28Z020.datum318 hm1) ⟨67735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum319 (mem338 Elkies28.K28Z020.datum319 hm2) ⟨67736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144940

namespace Row144941
local instance : Fact (Nat.Prime 854111) := ⟨Elkies28.K28Z020.datum321.prime⟩
noncomputable def split : SplitData 854111 where
  t0 := Elkies28.K28Z020.datum321.translatedRoot
  t1 := Elkies28.K28Z020.datum322.translatedRoot
  t2 := Elkies28.K28Z020.datum323.translatedRoot
  exponent := Elkies28.K28Z020.datum321.exponent
  root0 := Elkies28.K28Z020.datum321.root
  root1 := Elkies28.K28Z020.datum322.root
  root2 := Elkies28.K28Z020.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67738, by decide⟩ ⟨67739, by decide⟩ ⟨67740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144941) = [(67738, 2), (67739, 2), (67740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum321 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum322 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum323 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum321 (mem338 Elkies28.K28Z020.datum321 hm0) ⟨67738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum322 (mem338 Elkies28.K28Z020.datum322 hm1) ⟨67739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum323 (mem338 Elkies28.K28Z020.datum323 hm2) ⟨67740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144941

namespace Row144942
local instance : Fact (Nat.Prime 854123) := ⟨Elkies28.K28Z020.datum324.prime⟩
noncomputable def split : SplitData 854123 where
  t0 := Elkies28.K28Z020.datum324.translatedRoot
  t1 := Elkies28.K28Z020.datum325.translatedRoot
  t2 := Elkies28.K28Z020.datum326.translatedRoot
  exponent := Elkies28.K28Z020.datum324.exponent
  root0 := Elkies28.K28Z020.datum324.root
  root1 := Elkies28.K28Z020.datum325.root
  root2 := Elkies28.K28Z020.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67741, by decide⟩ ⟨67742, by decide⟩ ⟨67743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144942) = [(67741, 2), (67742, 2), (67743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum324 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum325 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum326 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum324 (mem338 Elkies28.K28Z020.datum324 hm0) ⟨67741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum325 (mem338 Elkies28.K28Z020.datum325 hm1) ⟨67742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum326 (mem338 Elkies28.K28Z020.datum326 hm2) ⟨67743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144942

namespace Row144943
local instance : Fact (Nat.Prime 854303) := ⟨Elkies28.K28Z020.datum333.prime⟩
noncomputable def split : SplitData 854303 where
  t0 := Elkies28.K28Z020.datum333.translatedRoot
  t1 := Elkies28.K28Z020.datum334.translatedRoot
  t2 := Elkies28.K28Z020.datum335.translatedRoot
  exponent := Elkies28.K28Z020.datum333.exponent
  root0 := Elkies28.K28Z020.datum333.root
  root1 := Elkies28.K28Z020.datum334.root
  root2 := Elkies28.K28Z020.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67750, by decide⟩ ⟨67751, by decide⟩ ⟨67752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144943) = [(67750, 2), (67751, 2), (67752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum333 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum334 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum335 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum333 (mem338 Elkies28.K28Z020.datum333 hm0) ⟨67750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum334 (mem338 Elkies28.K28Z020.datum334 hm1) ⟨67751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum335 (mem338 Elkies28.K28Z020.datum335 hm2) ⟨67752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144943

namespace Row144944
local instance : Fact (Nat.Prime 854407) := ⟨Elkies28.K28Z020.datum341.prime⟩
noncomputable def split : SplitData 854407 where
  t0 := Elkies28.K28Z020.datum341.translatedRoot
  t1 := Elkies28.K28Z020.datum342.translatedRoot
  t2 := Elkies28.K28Z020.datum343.translatedRoot
  exponent := Elkies28.K28Z020.datum341.exponent
  root0 := Elkies28.K28Z020.datum341.root
  root1 := Elkies28.K28Z020.datum342.root
  root2 := Elkies28.K28Z020.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67758, by decide⟩ ⟨67759, by decide⟩ ⟨67760, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144944) = [(67758, 2), (67759, 2), (67760, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum341 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum342 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum343 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum341 (mem338 Elkies28.K28Z020.datum341 hm0) ⟨67758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum342 (mem338 Elkies28.K28Z020.datum342 hm1) ⟨67759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum343 (mem338 Elkies28.K28Z020.datum343 hm2) ⟨67760, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144944

namespace Row144945
local instance : Fact (Nat.Prime 854423) := ⟨Elkies28.K28Z020.datum344.prime⟩
noncomputable def split : SplitData 854423 where
  t0 := Elkies28.K28Z020.datum344.translatedRoot
  t1 := Elkies28.K28Z020.datum345.translatedRoot
  t2 := Elkies28.K28Z020.datum346.translatedRoot
  exponent := Elkies28.K28Z020.datum344.exponent
  root0 := Elkies28.K28Z020.datum344.root
  root1 := Elkies28.K28Z020.datum345.root
  root2 := Elkies28.K28Z020.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67761, by decide⟩ ⟨67762, by decide⟩ ⟨67763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144945) = [(67761, 2), (67762, 2), (67763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum344 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum345 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum346 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum344 (mem338 Elkies28.K28Z020.datum344 hm0) ⟨67761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum345 (mem338 Elkies28.K28Z020.datum345 hm1) ⟨67762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum346 (mem338 Elkies28.K28Z020.datum346 hm2) ⟨67763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144945

namespace Row144946
local instance : Fact (Nat.Prime 854617) := ⟨Elkies28.K28Z020.datum353.prime⟩
noncomputable def split : SplitData 854617 where
  t0 := Elkies28.K28Z020.datum353.translatedRoot
  t1 := Elkies28.K28Z020.datum354.translatedRoot
  t2 := Elkies28.K28Z020.datum355.translatedRoot
  exponent := Elkies28.K28Z020.datum353.exponent
  root0 := Elkies28.K28Z020.datum353.root
  root1 := Elkies28.K28Z020.datum354.root
  root2 := Elkies28.K28Z020.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67770, by decide⟩ ⟨67771, by decide⟩ ⟨67772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144946) = [(67770, 2), (67771, 2), (67772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum353 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum354 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum355 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum353 (mem338 Elkies28.K28Z020.datum353 hm0) ⟨67770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum354 (mem338 Elkies28.K28Z020.datum354 hm1) ⟨67771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum355 (mem338 Elkies28.K28Z020.datum355 hm2) ⟨67772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144946

namespace Row144947
local instance : Fact (Nat.Prime 854621) := ⟨Elkies28.K28Z020.datum356.prime⟩
noncomputable def split : SplitData 854621 where
  t0 := Elkies28.K28Z020.datum356.translatedRoot
  t1 := Elkies28.K28Z020.datum357.translatedRoot
  t2 := Elkies28.K28Z020.datum358.translatedRoot
  exponent := Elkies28.K28Z020.datum356.exponent
  root0 := Elkies28.K28Z020.datum356.root
  root1 := Elkies28.K28Z020.datum357.root
  root2 := Elkies28.K28Z020.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67773, by decide⟩ ⟨67774, by decide⟩ ⟨67775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144947) = [(67773, 2), (67774, 2), (67775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum356 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum357 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum358 ∈ Elkies28.K28C338.rawData := by simp [Elkies28.K28C338.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum356 (mem338 Elkies28.K28Z020.datum356 hm0) ⟨67773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum357 (mem338 Elkies28.K28Z020.datum357 hm1) ⟨67774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum358 (mem338 Elkies28.K28Z020.datum358 hm2) ⟨67775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144947

def part000 : List (Fin 149155) := [rowFin 144848, rowFin 144849, rowFin 144850, rowFin 144851, rowFin 144852, rowFin 144853, rowFin 144854, rowFin 144855, rowFin 144856, rowFin 144857]

def part001 : List (Fin 149155) := [rowFin 144858, rowFin 144859, rowFin 144860, rowFin 144861, rowFin 144862, rowFin 144863, rowFin 144864, rowFin 144865, rowFin 144866, rowFin 144867]

def part002 : List (Fin 149155) := [rowFin 144868, rowFin 144869, rowFin 144870, rowFin 144871, rowFin 144872, rowFin 144873, rowFin 144874, rowFin 144875, rowFin 144876, rowFin 144877]

def part003 : List (Fin 149155) := [rowFin 144878, rowFin 144879, rowFin 144880, rowFin 144881, rowFin 144882, rowFin 144883, rowFin 144884, rowFin 144885, rowFin 144886, rowFin 144887]

def part004 : List (Fin 149155) := [rowFin 144888, rowFin 144889, rowFin 144890, rowFin 144891, rowFin 144892, rowFin 144893, rowFin 144894, rowFin 144895, rowFin 144896, rowFin 144897]

def part005 : List (Fin 149155) := [rowFin 144898, rowFin 144899, rowFin 144900, rowFin 144901, rowFin 144902, rowFin 144903, rowFin 144904, rowFin 144905, rowFin 144906, rowFin 144907]

def part006 : List (Fin 149155) := [rowFin 144908, rowFin 144909, rowFin 144910, rowFin 144911, rowFin 144912, rowFin 144913, rowFin 144914, rowFin 144915, rowFin 144916, rowFin 144917]

def part007 : List (Fin 149155) := [rowFin 144918, rowFin 144919, rowFin 144920, rowFin 144921, rowFin 144922, rowFin 144923, rowFin 144924, rowFin 144925, rowFin 144926, rowFin 144927]

def part008 : List (Fin 149155) := [rowFin 144928, rowFin 144929, rowFin 144930, rowFin 144931, rowFin 144932, rowFin 144933, rowFin 144934, rowFin 144935, rowFin 144936, rowFin 144937]

def part009 : List (Fin 149155) := [rowFin 144938, rowFin 144939, rowFin 144940, rowFin 144941, rowFin 144942, rowFin 144943, rowFin 144944, rowFin 144945, rowFin 144946, rowFin 144947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144848.done (And.intro Row144849.done (And.intro Row144850.done (And.intro Row144851.done (And.intro Row144852.done (And.intro Row144853.done (And.intro Row144854.done (And.intro Row144855.done (And.intro Row144856.done (Row144857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144858.done (And.intro Row144859.done (And.intro Row144860.done (And.intro Row144861.done (And.intro Row144862.done (And.intro Row144863.done (And.intro Row144864.done (And.intro Row144865.done (And.intro Row144866.done (Row144867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144868.done (And.intro Row144869.done (And.intro Row144870.done (And.intro Row144871.done (And.intro Row144872.done (And.intro Row144873.done (And.intro Row144874.done (And.intro Row144875.done (And.intro Row144876.done (Row144877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144878.done (And.intro Row144879.done (And.intro Row144880.done (And.intro Row144881.done (And.intro Row144882.done (And.intro Row144883.done (And.intro Row144884.done (And.intro Row144885.done (And.intro Row144886.done (Row144887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144888.done (And.intro Row144889.done (And.intro Row144890.done (And.intro Row144891.done (And.intro Row144892.done (And.intro Row144893.done (And.intro Row144894.done (And.intro Row144895.done (And.intro Row144896.done (Row144897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144898.done (And.intro Row144899.done (And.intro Row144900.done (And.intro Row144901.done (And.intro Row144902.done (And.intro Row144903.done (And.intro Row144904.done (And.intro Row144905.done (And.intro Row144906.done (Row144907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144908.done (And.intro Row144909.done (And.intro Row144910.done (And.intro Row144911.done (And.intro Row144912.done (And.intro Row144913.done (And.intro Row144914.done (And.intro Row144915.done (And.intro Row144916.done (Row144917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144918.done (And.intro Row144919.done (And.intro Row144920.done (And.intro Row144921.done (And.intro Row144922.done (And.intro Row144923.done (And.intro Row144924.done (And.intro Row144925.done (And.intro Row144926.done (Row144927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144928.done (And.intro Row144929.done (And.intro Row144930.done (And.intro Row144931.done (And.intro Row144932.done (And.intro Row144933.done (And.intro Row144934.done (And.intro Row144935.done (And.intro Row144936.done (Row144937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144938.done (And.intro Row144939.done (And.intro Row144940.done (And.intro Row144941.done (And.intro Row144942.done (And.intro Row144943.done (And.intro Row144944.done (And.intro Row144945.done (And.intro Row144946.done (Row144947.done)))))))))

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
end Elkies28.ScalarShards.G113
