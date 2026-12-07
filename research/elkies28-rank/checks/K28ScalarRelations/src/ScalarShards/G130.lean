import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z029
import roots.K28Z030

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G130
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem386 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C386.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem387 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C387.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem388 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C388.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N048.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row146548
local instance : Fact (Nat.Prime 982271) := ⟨Elkies28.K28Z029.datum794.prime⟩
noncomputable def split : SplitData 982271 where
  t0 := Elkies28.K28Z029.datum794.translatedRoot
  t1 := Elkies28.K28Z029.datum795.translatedRoot
  t2 := Elkies28.K28Z029.datum796.translatedRoot
  exponent := Elkies28.K28Z029.datum794.exponent
  root0 := Elkies28.K28Z029.datum794.root
  root1 := Elkies28.K28Z029.datum795.root
  root2 := Elkies28.K28Z029.datum796.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77211, by decide⟩ ⟨77212, by decide⟩ ⟨77213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146548) = [(77211, 2), (77212, 2), (77213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum794 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum795 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum796 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum794 (mem386 Elkies28.K28Z029.datum794 hm0) ⟨77211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum795 (mem386 Elkies28.K28Z029.datum795 hm1) ⟨77212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum796 (mem386 Elkies28.K28Z029.datum796 hm2) ⟨77213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146548

namespace Row146549
local instance : Fact (Nat.Prime 982321) := ⟨Elkies28.K28Z029.datum798.prime⟩
noncomputable def split : SplitData 982321 where
  t0 := Elkies28.K28Z029.datum798.translatedRoot
  t1 := Elkies28.K28Z029.datum799.translatedRoot
  t2 := Elkies28.K28Z029.datum800.translatedRoot
  exponent := Elkies28.K28Z029.datum798.exponent
  root0 := Elkies28.K28Z029.datum798.root
  root1 := Elkies28.K28Z029.datum799.root
  root2 := Elkies28.K28Z029.datum800.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77215, by decide⟩ ⟨77216, by decide⟩ ⟨77217, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146549) = [(77215, 2), (77216, 2), (77217, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum798 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum799 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum800 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum798 (mem386 Elkies28.K28Z029.datum798 hm0) ⟨77215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum799 (mem386 Elkies28.K28Z029.datum799 hm1) ⟨77216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum800 (mem386 Elkies28.K28Z029.datum800 hm2) ⟨77217, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146549

namespace Row146550
local instance : Fact (Nat.Prime 982571) := ⟨Elkies28.K28Z029.datum808.prime⟩
noncomputable def split : SplitData 982571 where
  t0 := Elkies28.K28Z029.datum808.translatedRoot
  t1 := Elkies28.K28Z029.datum809.translatedRoot
  t2 := Elkies28.K28Z029.datum810.translatedRoot
  exponent := Elkies28.K28Z029.datum808.exponent
  root0 := Elkies28.K28Z029.datum808.root
  root1 := Elkies28.K28Z029.datum809.root
  root2 := Elkies28.K28Z029.datum810.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77225, by decide⟩ ⟨77226, by decide⟩ ⟨77227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146550) = [(77225, 2), (77226, 2), (77227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum808 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum809 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum810 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum808 (mem386 Elkies28.K28Z029.datum808 hm0) ⟨77225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum809 (mem386 Elkies28.K28Z029.datum809 hm1) ⟨77226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum810 (mem386 Elkies28.K28Z029.datum810 hm2) ⟨77227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146550

namespace Row146551
local instance : Fact (Nat.Prime 982633) := ⟨Elkies28.K28Z029.datum816.prime⟩
noncomputable def split : SplitData 982633 where
  t0 := Elkies28.K28Z029.datum816.translatedRoot
  t1 := Elkies28.K28Z029.datum817.translatedRoot
  t2 := Elkies28.K28Z029.datum818.translatedRoot
  exponent := Elkies28.K28Z029.datum816.exponent
  root0 := Elkies28.K28Z029.datum816.root
  root1 := Elkies28.K28Z029.datum817.root
  root2 := Elkies28.K28Z029.datum818.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77233, by decide⟩ ⟨77234, by decide⟩ ⟨77235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146551) = [(77233, 2), (77234, 2), (77235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum816 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum817 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum818 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum816 (mem386 Elkies28.K28Z029.datum816 hm0) ⟨77233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum817 (mem386 Elkies28.K28Z029.datum817 hm1) ⟨77234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum818 (mem386 Elkies28.K28Z029.datum818 hm2) ⟨77235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146551

namespace Row146552
local instance : Fact (Nat.Prime 982643) := ⟨Elkies28.K28Z029.datum819.prime⟩
noncomputable def split : SplitData 982643 where
  t0 := Elkies28.K28Z029.datum819.translatedRoot
  t1 := Elkies28.K28Z029.datum820.translatedRoot
  t2 := Elkies28.K28Z029.datum821.translatedRoot
  exponent := Elkies28.K28Z029.datum819.exponent
  root0 := Elkies28.K28Z029.datum819.root
  root1 := Elkies28.K28Z029.datum820.root
  root2 := Elkies28.K28Z029.datum821.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77236, by decide⟩ ⟨77237, by decide⟩ ⟨77238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146552) = [(77236, 2), (77237, 2), (77238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum819 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum820 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum821 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum819 (mem386 Elkies28.K28Z029.datum819 hm0) ⟨77236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum820 (mem386 Elkies28.K28Z029.datum820 hm1) ⟨77237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum821 (mem386 Elkies28.K28Z029.datum821 hm2) ⟨77238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146552

namespace Row146553
local instance : Fact (Nat.Prime 982693) := ⟨Elkies28.K28Z029.datum823.prime⟩
noncomputable def split : SplitData 982693 where
  t0 := Elkies28.K28Z029.datum823.translatedRoot
  t1 := Elkies28.K28Z029.datum824.translatedRoot
  t2 := Elkies28.K28Z029.datum825.translatedRoot
  exponent := Elkies28.K28Z029.datum823.exponent
  root0 := Elkies28.K28Z029.datum823.root
  root1 := Elkies28.K28Z029.datum824.root
  root2 := Elkies28.K28Z029.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77240, by decide⟩ ⟨77241, by decide⟩ ⟨77242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146553) = [(77240, 2), (77241, 2), (77242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum823 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum824 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum825 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum823 (mem386 Elkies28.K28Z029.datum823 hm0) ⟨77240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum824 (mem386 Elkies28.K28Z029.datum824 hm1) ⟨77241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum825 (mem386 Elkies28.K28Z029.datum825 hm2) ⟨77242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146553

namespace Row146554
local instance : Fact (Nat.Prime 982777) := ⟨Elkies28.K28Z029.datum828.prime⟩
noncomputable def split : SplitData 982777 where
  t0 := Elkies28.K28Z029.datum828.translatedRoot
  t1 := Elkies28.K28Z029.datum829.translatedRoot
  t2 := Elkies28.K28Z029.datum830.translatedRoot
  exponent := Elkies28.K28Z029.datum828.exponent
  root0 := Elkies28.K28Z029.datum828.root
  root1 := Elkies28.K28Z029.datum829.root
  root2 := Elkies28.K28Z029.datum830.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77245, by decide⟩ ⟨77246, by decide⟩ ⟨77247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146554) = [(77245, 2), (77246, 2), (77247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum828 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum829 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum830 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum828 (mem386 Elkies28.K28Z029.datum828 hm0) ⟨77245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum829 (mem386 Elkies28.K28Z029.datum829 hm1) ⟨77246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum830 (mem386 Elkies28.K28Z029.datum830 hm2) ⟨77247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146554

namespace Row146555
local instance : Fact (Nat.Prime 982843) := ⟨Elkies28.K28Z029.datum833.prime⟩
noncomputable def split : SplitData 982843 where
  t0 := Elkies28.K28Z029.datum833.translatedRoot
  t1 := Elkies28.K28Z029.datum834.translatedRoot
  t2 := Elkies28.K28Z029.datum835.translatedRoot
  exponent := Elkies28.K28Z029.datum833.exponent
  root0 := Elkies28.K28Z029.datum833.root
  root1 := Elkies28.K28Z029.datum834.root
  root2 := Elkies28.K28Z029.datum835.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77250, by decide⟩ ⟨77251, by decide⟩ ⟨77252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146555) = [(77250, 2), (77251, 2), (77252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum833 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum834 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum835 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum833 (mem386 Elkies28.K28Z029.datum833 hm0) ⟨77250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum834 (mem386 Elkies28.K28Z029.datum834 hm1) ⟨77251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum835 (mem386 Elkies28.K28Z029.datum835 hm2) ⟨77252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146555

namespace Row146556
local instance : Fact (Nat.Prime 982871) := ⟨Elkies28.K28Z029.datum838.prime⟩
noncomputable def split : SplitData 982871 where
  t0 := Elkies28.K28Z029.datum838.translatedRoot
  t1 := Elkies28.K28Z029.datum839.translatedRoot
  t2 := Elkies28.K28Z029.datum840.translatedRoot
  exponent := Elkies28.K28Z029.datum838.exponent
  root0 := Elkies28.K28Z029.datum838.root
  root1 := Elkies28.K28Z029.datum839.root
  root2 := Elkies28.K28Z029.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77255, by decide⟩ ⟨77256, by decide⟩ ⟨77257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146556) = [(77255, 2), (77256, 2), (77257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum838 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum839 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum840 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum838 (mem386 Elkies28.K28Z029.datum838 hm0) ⟨77255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum839 (mem386 Elkies28.K28Z029.datum839 hm1) ⟨77256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum840 (mem386 Elkies28.K28Z029.datum840 hm2) ⟨77257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146556

namespace Row146557
local instance : Fact (Nat.Prime 982909) := ⟨Elkies28.K28Z029.datum842.prime⟩
noncomputable def split : SplitData 982909 where
  t0 := Elkies28.K28Z029.datum842.translatedRoot
  t1 := Elkies28.K28Z029.datum843.translatedRoot
  t2 := Elkies28.K28Z029.datum844.translatedRoot
  exponent := Elkies28.K28Z029.datum842.exponent
  root0 := Elkies28.K28Z029.datum842.root
  root1 := Elkies28.K28Z029.datum843.root
  root2 := Elkies28.K28Z029.datum844.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77259, by decide⟩ ⟨77260, by decide⟩ ⟨77261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146557) = [(77259, 2), (77260, 2), (77261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum842 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum843 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum844 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum842 (mem386 Elkies28.K28Z029.datum842 hm0) ⟨77259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum843 (mem386 Elkies28.K28Z029.datum843 hm1) ⟨77260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum844 (mem386 Elkies28.K28Z029.datum844 hm2) ⟨77261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146557

namespace Row146558
local instance : Fact (Nat.Prime 983123) := ⟨Elkies28.K28Z029.datum848.prime⟩
noncomputable def split : SplitData 983123 where
  t0 := Elkies28.K28Z029.datum848.translatedRoot
  t1 := Elkies28.K28Z029.datum849.translatedRoot
  t2 := Elkies28.K28Z029.datum850.translatedRoot
  exponent := Elkies28.K28Z029.datum848.exponent
  root0 := Elkies28.K28Z029.datum848.root
  root1 := Elkies28.K28Z029.datum849.root
  root2 := Elkies28.K28Z029.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77265, by decide⟩ ⟨77266, by decide⟩ ⟨77267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146558) = [(77265, 2), (77266, 2), (77267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum848 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum849 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum850 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum848 (mem386 Elkies28.K28Z029.datum848 hm0) ⟨77265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum849 (mem386 Elkies28.K28Z029.datum849 hm1) ⟨77266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum850 (mem386 Elkies28.K28Z029.datum850 hm2) ⟨77267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146558

namespace Row146559
local instance : Fact (Nat.Prime 983179) := ⟨Elkies28.K28Z029.datum854.prime⟩
noncomputable def split : SplitData 983179 where
  t0 := Elkies28.K28Z029.datum854.translatedRoot
  t1 := Elkies28.K28Z029.datum855.translatedRoot
  t2 := Elkies28.K28Z029.datum856.translatedRoot
  exponent := Elkies28.K28Z029.datum854.exponent
  root0 := Elkies28.K28Z029.datum854.root
  root1 := Elkies28.K28Z029.datum855.root
  root2 := Elkies28.K28Z029.datum856.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77271, by decide⟩ ⟨77272, by decide⟩ ⟨77273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146559) = [(77271, 2), (77272, 2), (77273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum854 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum855 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum856 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum854 (mem386 Elkies28.K28Z029.datum854 hm0) ⟨77271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum855 (mem386 Elkies28.K28Z029.datum855 hm1) ⟨77272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum856 (mem386 Elkies28.K28Z029.datum856 hm2) ⟨77273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146559

namespace Row146560
local instance : Fact (Nat.Prime 983189) := ⟨Elkies28.K28Z029.datum857.prime⟩
noncomputable def split : SplitData 983189 where
  t0 := Elkies28.K28Z029.datum857.translatedRoot
  t1 := Elkies28.K28Z029.datum858.translatedRoot
  t2 := Elkies28.K28Z029.datum859.translatedRoot
  exponent := Elkies28.K28Z029.datum857.exponent
  root0 := Elkies28.K28Z029.datum857.root
  root1 := Elkies28.K28Z029.datum858.root
  root2 := Elkies28.K28Z029.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77274, by decide⟩ ⟨77275, by decide⟩ ⟨77276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146560) = [(77274, 2), (77275, 2), (77276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum857 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum858 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum859 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum857 (mem386 Elkies28.K28Z029.datum857 hm0) ⟨77274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum858 (mem386 Elkies28.K28Z029.datum858 hm1) ⟨77275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum859 (mem386 Elkies28.K28Z029.datum859 hm2) ⟨77276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146560

namespace Row146561
local instance : Fact (Nat.Prime 983299) := ⟨Elkies28.K28Z029.datum863.prime⟩
noncomputable def split : SplitData 983299 where
  t0 := Elkies28.K28Z029.datum863.translatedRoot
  t1 := Elkies28.K28Z029.datum864.translatedRoot
  t2 := Elkies28.K28Z029.datum865.translatedRoot
  exponent := Elkies28.K28Z029.datum863.exponent
  root0 := Elkies28.K28Z029.datum863.root
  root1 := Elkies28.K28Z029.datum864.root
  root2 := Elkies28.K28Z029.datum865.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77280, by decide⟩ ⟨77281, by decide⟩ ⟨77282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146561) = [(77280, 2), (77281, 2), (77282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum863 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum864 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum865 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum863 (mem386 Elkies28.K28Z029.datum863 hm0) ⟨77280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum864 (mem386 Elkies28.K28Z029.datum864 hm1) ⟨77281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum865 (mem386 Elkies28.K28Z029.datum865 hm2) ⟨77282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146561

namespace Row146562
local instance : Fact (Nat.Prime 983317) := ⟨Elkies28.K28Z029.datum866.prime⟩
noncomputable def split : SplitData 983317 where
  t0 := Elkies28.K28Z029.datum866.translatedRoot
  t1 := Elkies28.K28Z029.datum867.translatedRoot
  t2 := Elkies28.K28Z029.datum868.translatedRoot
  exponent := Elkies28.K28Z029.datum866.exponent
  root0 := Elkies28.K28Z029.datum866.root
  root1 := Elkies28.K28Z029.datum867.root
  root2 := Elkies28.K28Z029.datum868.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77283, by decide⟩ ⟨77284, by decide⟩ ⟨77285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146562) = [(77283, 2), (77284, 2), (77285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum866 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum867 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum868 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum866 (mem386 Elkies28.K28Z029.datum866 hm0) ⟨77283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum867 (mem386 Elkies28.K28Z029.datum867 hm1) ⟨77284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum868 (mem386 Elkies28.K28Z029.datum868 hm2) ⟨77285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146562

namespace Row146563
local instance : Fact (Nat.Prime 983363) := ⟨Elkies28.K28Z029.datum872.prime⟩
noncomputable def split : SplitData 983363 where
  t0 := Elkies28.K28Z029.datum872.translatedRoot
  t1 := Elkies28.K28Z029.datum873.translatedRoot
  t2 := Elkies28.K28Z029.datum874.translatedRoot
  exponent := Elkies28.K28Z029.datum872.exponent
  root0 := Elkies28.K28Z029.datum872.root
  root1 := Elkies28.K28Z029.datum873.root
  root2 := Elkies28.K28Z029.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77289, by decide⟩ ⟨77290, by decide⟩ ⟨77291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146563) = [(77289, 2), (77290, 2), (77291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum872 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum873 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum874 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum872 (mem386 Elkies28.K28Z029.datum872 hm0) ⟨77289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum873 (mem386 Elkies28.K28Z029.datum873 hm1) ⟨77290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum874 (mem386 Elkies28.K28Z029.datum874 hm2) ⟨77291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146563

namespace Row146564
local instance : Fact (Nat.Prime 983377) := ⟨Elkies28.K28Z029.datum876.prime⟩
noncomputable def split : SplitData 983377 where
  t0 := Elkies28.K28Z029.datum876.translatedRoot
  t1 := Elkies28.K28Z029.datum877.translatedRoot
  t2 := Elkies28.K28Z029.datum878.translatedRoot
  exponent := Elkies28.K28Z029.datum876.exponent
  root0 := Elkies28.K28Z029.datum876.root
  root1 := Elkies28.K28Z029.datum877.root
  root2 := Elkies28.K28Z029.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77293, by decide⟩ ⟨77294, by decide⟩ ⟨77295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146564) = [(77293, 2), (77294, 2), (77295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum876 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum877 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum878 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum876 (mem386 Elkies28.K28Z029.datum876 hm0) ⟨77293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum877 (mem386 Elkies28.K28Z029.datum877 hm1) ⟨77294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum878 (mem386 Elkies28.K28Z029.datum878 hm2) ⟨77295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146564

namespace Row146565
local instance : Fact (Nat.Prime 983441) := ⟨Elkies28.K28Z029.datum880.prime⟩
noncomputable def split : SplitData 983441 where
  t0 := Elkies28.K28Z029.datum880.translatedRoot
  t1 := Elkies28.K28Z029.datum881.translatedRoot
  t2 := Elkies28.K28Z029.datum882.translatedRoot
  exponent := Elkies28.K28Z029.datum880.exponent
  root0 := Elkies28.K28Z029.datum880.root
  root1 := Elkies28.K28Z029.datum881.root
  root2 := Elkies28.K28Z029.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77297, by decide⟩ ⟨77298, by decide⟩ ⟨77299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146565) = [(77297, 2), (77298, 2), (77299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum880 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum881 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum882 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum880 (mem386 Elkies28.K28Z029.datum880 hm0) ⟨77297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum881 (mem386 Elkies28.K28Z029.datum881 hm1) ⟨77298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum882 (mem386 Elkies28.K28Z029.datum882 hm2) ⟨77299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146565

namespace Row146566
local instance : Fact (Nat.Prime 983461) := ⟨Elkies28.K28Z029.datum885.prime⟩
noncomputable def split : SplitData 983461 where
  t0 := Elkies28.K28Z029.datum885.translatedRoot
  t1 := Elkies28.K28Z029.datum886.translatedRoot
  t2 := Elkies28.K28Z029.datum887.translatedRoot
  exponent := Elkies28.K28Z029.datum885.exponent
  root0 := Elkies28.K28Z029.datum885.root
  root1 := Elkies28.K28Z029.datum886.root
  root2 := Elkies28.K28Z029.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77302, by decide⟩ ⟨77303, by decide⟩ ⟨77304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146566) = [(77302, 2), (77303, 2), (77304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum885 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum886 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum887 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum885 (mem386 Elkies28.K28Z029.datum885 hm0) ⟨77302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum886 (mem386 Elkies28.K28Z029.datum886 hm1) ⟨77303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum887 (mem386 Elkies28.K28Z029.datum887 hm2) ⟨77304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146566

namespace Row146567
local instance : Fact (Nat.Prime 983491) := ⟨Elkies28.K28Z029.datum888.prime⟩
noncomputable def split : SplitData 983491 where
  t0 := Elkies28.K28Z029.datum888.translatedRoot
  t1 := Elkies28.K28Z029.datum889.translatedRoot
  t2 := Elkies28.K28Z029.datum890.translatedRoot
  exponent := Elkies28.K28Z029.datum888.exponent
  root0 := Elkies28.K28Z029.datum888.root
  root1 := Elkies28.K28Z029.datum889.root
  root2 := Elkies28.K28Z029.datum890.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77305, by decide⟩ ⟨77306, by decide⟩ ⟨77307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146567) = [(77305, 2), (77306, 2), (77307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum888 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum889 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum890 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum888 (mem386 Elkies28.K28Z029.datum888 hm0) ⟨77305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum889 (mem386 Elkies28.K28Z029.datum889 hm1) ⟨77306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum890 (mem386 Elkies28.K28Z029.datum890 hm2) ⟨77307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146567

namespace Row146568
local instance : Fact (Nat.Prime 983699) := ⟨Elkies28.K28Z029.datum897.prime⟩
noncomputable def split : SplitData 983699 where
  t0 := Elkies28.K28Z029.datum897.translatedRoot
  t1 := Elkies28.K28Z029.datum898.translatedRoot
  t2 := Elkies28.K28Z029.datum899.translatedRoot
  exponent := Elkies28.K28Z029.datum897.exponent
  root0 := Elkies28.K28Z029.datum897.root
  root1 := Elkies28.K28Z029.datum898.root
  root2 := Elkies28.K28Z029.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77314, by decide⟩ ⟨77315, by decide⟩ ⟨77316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146568) = [(77314, 2), (77315, 2), (77316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum897 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum898 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum899 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum897 (mem386 Elkies28.K28Z029.datum897 hm0) ⟨77314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum898 (mem386 Elkies28.K28Z029.datum898 hm1) ⟨77315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum899 (mem386 Elkies28.K28Z029.datum899 hm2) ⟨77316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146568

namespace Row146569
local instance : Fact (Nat.Prime 983737) := ⟨Elkies28.K28Z029.datum901.prime⟩
noncomputable def split : SplitData 983737 where
  t0 := Elkies28.K28Z029.datum901.translatedRoot
  t1 := Elkies28.K28Z029.datum902.translatedRoot
  t2 := Elkies28.K28Z029.datum903.translatedRoot
  exponent := Elkies28.K28Z029.datum901.exponent
  root0 := Elkies28.K28Z029.datum901.root
  root1 := Elkies28.K28Z029.datum902.root
  root2 := Elkies28.K28Z029.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77318, by decide⟩ ⟨77319, by decide⟩ ⟨77320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146569) = [(77318, 2), (77319, 2), (77320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum901 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum902 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum903 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum901 (mem386 Elkies28.K28Z029.datum901 hm0) ⟨77318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum902 (mem386 Elkies28.K28Z029.datum902 hm1) ⟨77319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum903 (mem386 Elkies28.K28Z029.datum903 hm2) ⟨77320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146569

namespace Row146570
local instance : Fact (Nat.Prime 983771) := ⟨Elkies28.K28Z029.datum904.prime⟩
noncomputable def split : SplitData 983771 where
  t0 := Elkies28.K28Z029.datum904.translatedRoot
  t1 := Elkies28.K28Z029.datum905.translatedRoot
  t2 := Elkies28.K28Z029.datum906.translatedRoot
  exponent := Elkies28.K28Z029.datum904.exponent
  root0 := Elkies28.K28Z029.datum904.root
  root1 := Elkies28.K28Z029.datum905.root
  root2 := Elkies28.K28Z029.datum906.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77321, by decide⟩ ⟨77322, by decide⟩ ⟨77323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146570) = [(77321, 2), (77322, 2), (77323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum904 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum905 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum906 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum904 (mem386 Elkies28.K28Z029.datum904 hm0) ⟨77321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum905 (mem386 Elkies28.K28Z029.datum905 hm1) ⟨77322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum906 (mem386 Elkies28.K28Z029.datum906 hm2) ⟨77323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146570

namespace Row146571
local instance : Fact (Nat.Prime 983803) := ⟨Elkies28.K28Z029.datum908.prime⟩
noncomputable def split : SplitData 983803 where
  t0 := Elkies28.K28Z029.datum908.translatedRoot
  t1 := Elkies28.K28Z029.datum909.translatedRoot
  t2 := Elkies28.K28Z029.datum910.translatedRoot
  exponent := Elkies28.K28Z029.datum908.exponent
  root0 := Elkies28.K28Z029.datum908.root
  root1 := Elkies28.K28Z029.datum909.root
  root2 := Elkies28.K28Z029.datum910.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77325, by decide⟩ ⟨77326, by decide⟩ ⟨77327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146571) = [(77325, 2), (77326, 2), (77327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum908 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum909 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum910 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum908 (mem386 Elkies28.K28Z029.datum908 hm0) ⟨77325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum909 (mem386 Elkies28.K28Z029.datum909 hm1) ⟨77326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum910 (mem386 Elkies28.K28Z029.datum910 hm2) ⟨77327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146571

namespace Row146572
local instance : Fact (Nat.Prime 983987) := ⟨Elkies28.K28Z029.datum918.prime⟩
noncomputable def split : SplitData 983987 where
  t0 := Elkies28.K28Z029.datum918.translatedRoot
  t1 := Elkies28.K28Z029.datum919.translatedRoot
  t2 := Elkies28.K28Z029.datum920.translatedRoot
  exponent := Elkies28.K28Z029.datum918.exponent
  root0 := Elkies28.K28Z029.datum918.root
  root1 := Elkies28.K28Z029.datum919.root
  root2 := Elkies28.K28Z029.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77335, by decide⟩ ⟨77336, by decide⟩ ⟨77337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146572) = [(77335, 2), (77336, 2), (77337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum918 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum919 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum920 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum918 (mem386 Elkies28.K28Z029.datum918 hm0) ⟨77335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum919 (mem386 Elkies28.K28Z029.datum919 hm1) ⟨77336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum920 (mem386 Elkies28.K28Z029.datum920 hm2) ⟨77337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146572

namespace Row146573
local instance : Fact (Nat.Prime 984037) := ⟨Elkies28.K28Z029.datum923.prime⟩
noncomputable def split : SplitData 984037 where
  t0 := Elkies28.K28Z029.datum923.translatedRoot
  t1 := Elkies28.K28Z029.datum924.translatedRoot
  t2 := Elkies28.K28Z029.datum925.translatedRoot
  exponent := Elkies28.K28Z029.datum923.exponent
  root0 := Elkies28.K28Z029.datum923.root
  root1 := Elkies28.K28Z029.datum924.root
  root2 := Elkies28.K28Z029.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77340, by decide⟩ ⟨77341, by decide⟩ ⟨77342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146573) = [(77340, 2), (77341, 2), (77342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum923 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum924 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum925 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum923 (mem386 Elkies28.K28Z029.datum923 hm0) ⟨77340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum924 (mem386 Elkies28.K28Z029.datum924 hm1) ⟨77341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum925 (mem386 Elkies28.K28Z029.datum925 hm2) ⟨77342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146573

namespace Row146574
local instance : Fact (Nat.Prime 984149) := ⟨Elkies28.K28Z029.datum929.prime⟩
noncomputable def split : SplitData 984149 where
  t0 := Elkies28.K28Z029.datum929.translatedRoot
  t1 := Elkies28.K28Z029.datum930.translatedRoot
  t2 := Elkies28.K28Z029.datum931.translatedRoot
  exponent := Elkies28.K28Z029.datum929.exponent
  root0 := Elkies28.K28Z029.datum929.root
  root1 := Elkies28.K28Z029.datum930.root
  root2 := Elkies28.K28Z029.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77346, by decide⟩ ⟨77347, by decide⟩ ⟨77348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146574) = [(77346, 2), (77347, 2), (77348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum929 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum930 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum931 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum929 (mem386 Elkies28.K28Z029.datum929 hm0) ⟨77346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum930 (mem386 Elkies28.K28Z029.datum930 hm1) ⟨77347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum931 (mem386 Elkies28.K28Z029.datum931 hm2) ⟨77348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146574

namespace Row146575
local instance : Fact (Nat.Prime 984199) := ⟨Elkies28.K28Z029.datum933.prime⟩
noncomputable def split : SplitData 984199 where
  t0 := Elkies28.K28Z029.datum933.translatedRoot
  t1 := Elkies28.K28Z029.datum934.translatedRoot
  t2 := Elkies28.K28Z029.datum935.translatedRoot
  exponent := Elkies28.K28Z029.datum933.exponent
  root0 := Elkies28.K28Z029.datum933.root
  root1 := Elkies28.K28Z029.datum934.root
  root2 := Elkies28.K28Z029.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77350, by decide⟩ ⟨77351, by decide⟩ ⟨77352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146575) = [(77350, 2), (77351, 2), (77352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum933 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum934 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum935 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum933 (mem386 Elkies28.K28Z029.datum933 hm0) ⟨77350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum934 (mem386 Elkies28.K28Z029.datum934 hm1) ⟨77351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum935 (mem386 Elkies28.K28Z029.datum935 hm2) ⟨77352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146575

namespace Row146576
local instance : Fact (Nat.Prime 984323) := ⟨Elkies28.K28Z029.datum938.prime⟩
noncomputable def split : SplitData 984323 where
  t0 := Elkies28.K28Z029.datum938.translatedRoot
  t1 := Elkies28.K28Z029.datum939.translatedRoot
  t2 := Elkies28.K28Z029.datum940.translatedRoot
  exponent := Elkies28.K28Z029.datum938.exponent
  root0 := Elkies28.K28Z029.datum938.root
  root1 := Elkies28.K28Z029.datum939.root
  root2 := Elkies28.K28Z029.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77355, by decide⟩ ⟨77356, by decide⟩ ⟨77357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146576) = [(77355, 2), (77356, 2), (77357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum938 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum939 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum940 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum938 (mem386 Elkies28.K28Z029.datum938 hm0) ⟨77355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum939 (mem386 Elkies28.K28Z029.datum939 hm1) ⟨77356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum940 (mem386 Elkies28.K28Z029.datum940 hm2) ⟨77357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146576

namespace Row146577
local instance : Fact (Nat.Prime 984341) := ⟨Elkies28.K28Z029.datum942.prime⟩
noncomputable def split : SplitData 984341 where
  t0 := Elkies28.K28Z029.datum942.translatedRoot
  t1 := Elkies28.K28Z029.datum943.translatedRoot
  t2 := Elkies28.K28Z029.datum944.translatedRoot
  exponent := Elkies28.K28Z029.datum942.exponent
  root0 := Elkies28.K28Z029.datum942.root
  root1 := Elkies28.K28Z029.datum943.root
  root2 := Elkies28.K28Z029.datum944.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77359, by decide⟩ ⟨77360, by decide⟩ ⟨77361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146577) = [(77359, 2), (77360, 2), (77361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum942 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum943 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum944 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum942 (mem386 Elkies28.K28Z029.datum942 hm0) ⟨77359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum943 (mem386 Elkies28.K28Z029.datum943 hm1) ⟨77360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum944 (mem386 Elkies28.K28Z029.datum944 hm2) ⟨77361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146577

namespace Row146578
local instance : Fact (Nat.Prime 984349) := ⟨Elkies28.K28Z029.datum945.prime⟩
noncomputable def split : SplitData 984349 where
  t0 := Elkies28.K28Z029.datum945.translatedRoot
  t1 := Elkies28.K28Z029.datum946.translatedRoot
  t2 := Elkies28.K28Z029.datum947.translatedRoot
  exponent := Elkies28.K28Z029.datum945.exponent
  root0 := Elkies28.K28Z029.datum945.root
  root1 := Elkies28.K28Z029.datum946.root
  root2 := Elkies28.K28Z029.datum947.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77362, by decide⟩ ⟨77363, by decide⟩ ⟨77364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146578) = [(77362, 2), (77363, 2), (77364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum945 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum946 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum947 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum945 (mem386 Elkies28.K28Z029.datum945 hm0) ⟨77362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum946 (mem386 Elkies28.K28Z029.datum946 hm1) ⟨77363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum947 (mem386 Elkies28.K28Z029.datum947 hm2) ⟨77364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146578

namespace Row146579
local instance : Fact (Nat.Prime 984437) := ⟨Elkies28.K28Z029.datum951.prime⟩
noncomputable def split : SplitData 984437 where
  t0 := Elkies28.K28Z029.datum951.translatedRoot
  t1 := Elkies28.K28Z029.datum952.translatedRoot
  t2 := Elkies28.K28Z029.datum953.translatedRoot
  exponent := Elkies28.K28Z029.datum951.exponent
  root0 := Elkies28.K28Z029.datum951.root
  root1 := Elkies28.K28Z029.datum952.root
  root2 := Elkies28.K28Z029.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77368, by decide⟩ ⟨77369, by decide⟩ ⟨77370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146579) = [(77368, 2), (77369, 2), (77370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum951 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum952 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum953 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum951 (mem386 Elkies28.K28Z029.datum951 hm0) ⟨77368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum952 (mem386 Elkies28.K28Z029.datum952 hm1) ⟨77369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum953 (mem386 Elkies28.K28Z029.datum953 hm2) ⟨77370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146579

namespace Row146580
local instance : Fact (Nat.Prime 984457) := ⟨Elkies28.K28Z029.datum954.prime⟩
noncomputable def split : SplitData 984457 where
  t0 := Elkies28.K28Z029.datum954.translatedRoot
  t1 := Elkies28.K28Z029.datum955.translatedRoot
  t2 := Elkies28.K28Z029.datum956.translatedRoot
  exponent := Elkies28.K28Z029.datum954.exponent
  root0 := Elkies28.K28Z029.datum954.root
  root1 := Elkies28.K28Z029.datum955.root
  root2 := Elkies28.K28Z029.datum956.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77371, by decide⟩ ⟨77372, by decide⟩ ⟨77373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146580) = [(77371, 2), (77372, 2), (77373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum954 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum955 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum956 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum954 (mem386 Elkies28.K28Z029.datum954 hm0) ⟨77371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum955 (mem386 Elkies28.K28Z029.datum955 hm1) ⟨77372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum956 (mem386 Elkies28.K28Z029.datum956 hm2) ⟨77373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146580

namespace Row146581
local instance : Fact (Nat.Prime 984583) := ⟨Elkies28.K28Z029.datum961.prime⟩
noncomputable def split : SplitData 984583 where
  t0 := Elkies28.K28Z029.datum961.translatedRoot
  t1 := Elkies28.K28Z029.datum962.translatedRoot
  t2 := Elkies28.K28Z029.datum963.translatedRoot
  exponent := Elkies28.K28Z029.datum961.exponent
  root0 := Elkies28.K28Z029.datum961.root
  root1 := Elkies28.K28Z029.datum962.root
  root2 := Elkies28.K28Z029.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77378, by decide⟩ ⟨77379, by decide⟩ ⟨77380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146581) = [(77378, 2), (77379, 2), (77380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum961 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum962 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum963 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum961 (mem386 Elkies28.K28Z029.datum961 hm0) ⟨77378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum962 (mem386 Elkies28.K28Z029.datum962 hm1) ⟨77379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum963 (mem386 Elkies28.K28Z029.datum963 hm2) ⟨77380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146581

namespace Row146582
local instance : Fact (Nat.Prime 984587) := ⟨Elkies28.K28Z029.datum964.prime⟩
noncomputable def split : SplitData 984587 where
  t0 := Elkies28.K28Z029.datum964.translatedRoot
  t1 := Elkies28.K28Z029.datum965.translatedRoot
  t2 := Elkies28.K28Z029.datum966.translatedRoot
  exponent := Elkies28.K28Z029.datum964.exponent
  root0 := Elkies28.K28Z029.datum964.root
  root1 := Elkies28.K28Z029.datum965.root
  root2 := Elkies28.K28Z029.datum966.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77381, by decide⟩ ⟨77382, by decide⟩ ⟨77383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146582) = [(77381, 2), (77382, 2), (77383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum964 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum965 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum966 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum964 (mem386 Elkies28.K28Z029.datum964 hm0) ⟨77381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum965 (mem386 Elkies28.K28Z029.datum965 hm1) ⟨77382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum966 (mem386 Elkies28.K28Z029.datum966 hm2) ⟨77383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146582

namespace Row146583
local instance : Fact (Nat.Prime 984617) := ⟨Elkies28.K28Z029.datum968.prime⟩
noncomputable def split : SplitData 984617 where
  t0 := Elkies28.K28Z029.datum968.translatedRoot
  t1 := Elkies28.K28Z029.datum969.translatedRoot
  t2 := Elkies28.K28Z029.datum970.translatedRoot
  exponent := Elkies28.K28Z029.datum968.exponent
  root0 := Elkies28.K28Z029.datum968.root
  root1 := Elkies28.K28Z029.datum969.root
  root2 := Elkies28.K28Z029.datum970.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77385, by decide⟩ ⟨77386, by decide⟩ ⟨77387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146583) = [(77385, 2), (77386, 2), (77387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum968 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum969 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum970 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum968 (mem386 Elkies28.K28Z029.datum968 hm0) ⟨77385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum969 (mem386 Elkies28.K28Z029.datum969 hm1) ⟨77386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum970 (mem386 Elkies28.K28Z029.datum970 hm2) ⟨77387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146583

namespace Row146584
local instance : Fact (Nat.Prime 984707) := ⟨Elkies28.K28Z029.datum972.prime⟩
noncomputable def split : SplitData 984707 where
  t0 := Elkies28.K28Z029.datum972.translatedRoot
  t1 := Elkies28.K28Z029.datum973.translatedRoot
  t2 := Elkies28.K28Z029.datum974.translatedRoot
  exponent := Elkies28.K28Z029.datum972.exponent
  root0 := Elkies28.K28Z029.datum972.root
  root1 := Elkies28.K28Z029.datum973.root
  root2 := Elkies28.K28Z029.datum974.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77389, by decide⟩ ⟨77390, by decide⟩ ⟨77391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146584) = [(77389, 2), (77390, 2), (77391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum972 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum973 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum974 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum972 (mem386 Elkies28.K28Z029.datum972 hm0) ⟨77389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum973 (mem386 Elkies28.K28Z029.datum973 hm1) ⟨77390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum974 (mem386 Elkies28.K28Z029.datum974 hm2) ⟨77391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146584

namespace Row146585
local instance : Fact (Nat.Prime 984733) := ⟨Elkies28.K28Z029.datum975.prime⟩
noncomputable def split : SplitData 984733 where
  t0 := Elkies28.K28Z029.datum975.translatedRoot
  t1 := Elkies28.K28Z029.datum976.translatedRoot
  t2 := Elkies28.K28Z029.datum977.translatedRoot
  exponent := Elkies28.K28Z029.datum975.exponent
  root0 := Elkies28.K28Z029.datum975.root
  root1 := Elkies28.K28Z029.datum976.root
  root2 := Elkies28.K28Z029.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77392, by decide⟩ ⟨77393, by decide⟩ ⟨77394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146585) = [(77392, 2), (77393, 2), (77394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum975 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum976 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum977 ∈ Elkies28.K28C386.rawData := by simp [Elkies28.K28C386.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum975 (mem386 Elkies28.K28Z029.datum975 hm0) ⟨77392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum976 (mem386 Elkies28.K28Z029.datum976 hm1) ⟨77393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum977 (mem386 Elkies28.K28Z029.datum977 hm2) ⟨77394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146585

namespace Row146586
local instance : Fact (Nat.Prime 984931) := ⟨Elkies28.K28Z029.datum989.prime⟩
noncomputable def split : SplitData 984931 where
  t0 := Elkies28.K28Z029.datum989.translatedRoot
  t1 := Elkies28.K28Z029.datum990.translatedRoot
  t2 := Elkies28.K28Z029.datum991.translatedRoot
  exponent := Elkies28.K28Z029.datum989.exponent
  root0 := Elkies28.K28Z029.datum989.root
  root1 := Elkies28.K28Z029.datum990.root
  root2 := Elkies28.K28Z029.datum991.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77406, by decide⟩ ⟨77407, by decide⟩ ⟨77408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146586) = [(77406, 2), (77407, 2), (77408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum989 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum990 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum991 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z029.datum989 (mem387 Elkies28.K28Z029.datum989 hm0) ⟨77406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum990 (mem387 Elkies28.K28Z029.datum990 hm1) ⟨77407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z029.datum991 (mem387 Elkies28.K28Z029.datum991 hm2) ⟨77408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146586

namespace Row146587
local instance : Fact (Nat.Prime 985129) := ⟨Elkies28.K28Z030.datum000.prime⟩
noncomputable def split : SplitData 985129 where
  t0 := Elkies28.K28Z030.datum000.translatedRoot
  t1 := Elkies28.K28Z030.datum001.translatedRoot
  t2 := Elkies28.K28Z030.datum002.translatedRoot
  exponent := Elkies28.K28Z030.datum000.exponent
  root0 := Elkies28.K28Z030.datum000.root
  root1 := Elkies28.K28Z030.datum001.root
  root2 := Elkies28.K28Z030.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77417, by decide⟩ ⟨77418, by decide⟩ ⟨77419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146587) = [(77417, 2), (77418, 2), (77419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum000 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum001 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum002 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum000 (mem387 Elkies28.K28Z030.datum000 hm0) ⟨77417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum001 (mem387 Elkies28.K28Z030.datum001 hm1) ⟨77418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum002 (mem387 Elkies28.K28Z030.datum002 hm2) ⟨77419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146587

namespace Row146588
local instance : Fact (Nat.Prime 985213) := ⟨Elkies28.K28Z030.datum004.prime⟩
noncomputable def split : SplitData 985213 where
  t0 := Elkies28.K28Z030.datum004.translatedRoot
  t1 := Elkies28.K28Z030.datum005.translatedRoot
  t2 := Elkies28.K28Z030.datum006.translatedRoot
  exponent := Elkies28.K28Z030.datum004.exponent
  root0 := Elkies28.K28Z030.datum004.root
  root1 := Elkies28.K28Z030.datum005.root
  root2 := Elkies28.K28Z030.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77421, by decide⟩ ⟨77422, by decide⟩ ⟨77423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146588) = [(77421, 2), (77422, 2), (77423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum004 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum005 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum006 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum004 (mem387 Elkies28.K28Z030.datum004 hm0) ⟨77421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum005 (mem387 Elkies28.K28Z030.datum005 hm1) ⟨77422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum006 (mem387 Elkies28.K28Z030.datum006 hm2) ⟨77423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146588

namespace Row146589
local instance : Fact (Nat.Prime 985291) := ⟨Elkies28.K28Z030.datum010.prime⟩
noncomputable def split : SplitData 985291 where
  t0 := Elkies28.K28Z030.datum010.translatedRoot
  t1 := Elkies28.K28Z030.datum011.translatedRoot
  t2 := Elkies28.K28Z030.datum012.translatedRoot
  exponent := Elkies28.K28Z030.datum010.exponent
  root0 := Elkies28.K28Z030.datum010.root
  root1 := Elkies28.K28Z030.datum011.root
  root2 := Elkies28.K28Z030.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77427, by decide⟩ ⟨77428, by decide⟩ ⟨77429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146589) = [(77427, 2), (77428, 2), (77429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum010 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum011 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum012 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum010 (mem387 Elkies28.K28Z030.datum010 hm0) ⟨77427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum011 (mem387 Elkies28.K28Z030.datum011 hm1) ⟨77428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum012 (mem387 Elkies28.K28Z030.datum012 hm2) ⟨77429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146589

namespace Row146590
local instance : Fact (Nat.Prime 985339) := ⟨Elkies28.K28Z030.datum016.prime⟩
noncomputable def split : SplitData 985339 where
  t0 := Elkies28.K28Z030.datum016.translatedRoot
  t1 := Elkies28.K28Z030.datum017.translatedRoot
  t2 := Elkies28.K28Z030.datum018.translatedRoot
  exponent := Elkies28.K28Z030.datum016.exponent
  root0 := Elkies28.K28Z030.datum016.root
  root1 := Elkies28.K28Z030.datum017.root
  root2 := Elkies28.K28Z030.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77433, by decide⟩ ⟨77434, by decide⟩ ⟨77435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146590) = [(77433, 2), (77434, 2), (77435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum016 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum017 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum018 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum016 (mem387 Elkies28.K28Z030.datum016 hm0) ⟨77433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum017 (mem387 Elkies28.K28Z030.datum017 hm1) ⟨77434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum018 (mem387 Elkies28.K28Z030.datum018 hm2) ⟨77435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146590

namespace Row146591
local instance : Fact (Nat.Prime 985399) := ⟨Elkies28.K28Z030.datum021.prime⟩
noncomputable def split : SplitData 985399 where
  t0 := Elkies28.K28Z030.datum021.translatedRoot
  t1 := Elkies28.K28Z030.datum022.translatedRoot
  t2 := Elkies28.K28Z030.datum023.translatedRoot
  exponent := Elkies28.K28Z030.datum021.exponent
  root0 := Elkies28.K28Z030.datum021.root
  root1 := Elkies28.K28Z030.datum022.root
  root2 := Elkies28.K28Z030.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77438, by decide⟩ ⟨77439, by decide⟩ ⟨77440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146591) = [(77438, 2), (77439, 2), (77440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum021 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum022 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum023 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum021 (mem387 Elkies28.K28Z030.datum021 hm0) ⟨77438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum022 (mem387 Elkies28.K28Z030.datum022 hm1) ⟨77439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum023 (mem387 Elkies28.K28Z030.datum023 hm2) ⟨77440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146591

namespace Row146592
local instance : Fact (Nat.Prime 985499) := ⟨Elkies28.K28Z030.datum030.prime⟩
noncomputable def split : SplitData 985499 where
  t0 := Elkies28.K28Z030.datum030.translatedRoot
  t1 := Elkies28.K28Z030.datum031.translatedRoot
  t2 := Elkies28.K28Z030.datum032.translatedRoot
  exponent := Elkies28.K28Z030.datum030.exponent
  root0 := Elkies28.K28Z030.datum030.root
  root1 := Elkies28.K28Z030.datum031.root
  root2 := Elkies28.K28Z030.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77447, by decide⟩ ⟨77448, by decide⟩ ⟨77449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146592) = [(77447, 2), (77448, 2), (77449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum030 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum031 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum032 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum030 (mem387 Elkies28.K28Z030.datum030 hm0) ⟨77447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum031 (mem387 Elkies28.K28Z030.datum031 hm1) ⟨77448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum032 (mem387 Elkies28.K28Z030.datum032 hm2) ⟨77449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146592

namespace Row146593
local instance : Fact (Nat.Prime 985703) := ⟨Elkies28.K28Z030.datum038.prime⟩
noncomputable def split : SplitData 985703 where
  t0 := Elkies28.K28Z030.datum038.translatedRoot
  t1 := Elkies28.K28Z030.datum039.translatedRoot
  t2 := Elkies28.K28Z030.datum040.translatedRoot
  exponent := Elkies28.K28Z030.datum038.exponent
  root0 := Elkies28.K28Z030.datum038.root
  root1 := Elkies28.K28Z030.datum039.root
  root2 := Elkies28.K28Z030.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77455, by decide⟩ ⟨77456, by decide⟩ ⟨77457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146593) = [(77455, 2), (77456, 2), (77457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum038 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum039 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum040 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum038 (mem387 Elkies28.K28Z030.datum038 hm0) ⟨77455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum039 (mem387 Elkies28.K28Z030.datum039 hm1) ⟨77456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum040 (mem387 Elkies28.K28Z030.datum040 hm2) ⟨77457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146593

namespace Row146594
local instance : Fact (Nat.Prime 985799) := ⟨Elkies28.K28Z030.datum046.prime⟩
noncomputable def split : SplitData 985799 where
  t0 := Elkies28.K28Z030.datum046.translatedRoot
  t1 := Elkies28.K28Z030.datum047.translatedRoot
  t2 := Elkies28.K28Z030.datum048.translatedRoot
  exponent := Elkies28.K28Z030.datum046.exponent
  root0 := Elkies28.K28Z030.datum046.root
  root1 := Elkies28.K28Z030.datum047.root
  root2 := Elkies28.K28Z030.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77463, by decide⟩ ⟨77464, by decide⟩ ⟨77465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146594) = [(77463, 2), (77464, 2), (77465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum046 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum047 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum048 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum046 (mem387 Elkies28.K28Z030.datum046 hm0) ⟨77463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum047 (mem387 Elkies28.K28Z030.datum047 hm1) ⟨77464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum048 (mem387 Elkies28.K28Z030.datum048 hm2) ⟨77465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146594

namespace Row146595
local instance : Fact (Nat.Prime 985921) := ⟨Elkies28.K28Z030.datum053.prime⟩
noncomputable def split : SplitData 985921 where
  t0 := Elkies28.K28Z030.datum053.translatedRoot
  t1 := Elkies28.K28Z030.datum054.translatedRoot
  t2 := Elkies28.K28Z030.datum055.translatedRoot
  exponent := Elkies28.K28Z030.datum053.exponent
  root0 := Elkies28.K28Z030.datum053.root
  root1 := Elkies28.K28Z030.datum054.root
  root2 := Elkies28.K28Z030.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77470, by decide⟩ ⟨77471, by decide⟩ ⟨77472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146595) = [(77470, 2), (77471, 2), (77472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum053 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum054 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum055 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum053 (mem387 Elkies28.K28Z030.datum053 hm0) ⟨77470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum054 (mem387 Elkies28.K28Z030.datum054 hm1) ⟨77471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum055 (mem387 Elkies28.K28Z030.datum055 hm2) ⟨77472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146595

namespace Row146596
local instance : Fact (Nat.Prime 985979) := ⟨Elkies28.K28Z030.datum060.prime⟩
noncomputable def split : SplitData 985979 where
  t0 := Elkies28.K28Z030.datum060.translatedRoot
  t1 := Elkies28.K28Z030.datum061.translatedRoot
  t2 := Elkies28.K28Z030.datum062.translatedRoot
  exponent := Elkies28.K28Z030.datum060.exponent
  root0 := Elkies28.K28Z030.datum060.root
  root1 := Elkies28.K28Z030.datum061.root
  root2 := Elkies28.K28Z030.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77477, by decide⟩ ⟨77478, by decide⟩ ⟨77479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146596) = [(77477, 2), (77478, 2), (77479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum060 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum061 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum062 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum060 (mem387 Elkies28.K28Z030.datum060 hm0) ⟨77477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum061 (mem387 Elkies28.K28Z030.datum061 hm1) ⟨77478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum062 (mem387 Elkies28.K28Z030.datum062 hm2) ⟨77479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146596

namespace Row146597
local instance : Fact (Nat.Prime 986047) := ⟨Elkies28.K28Z030.datum067.prime⟩
noncomputable def split : SplitData 986047 where
  t0 := Elkies28.K28Z030.datum067.translatedRoot
  t1 := Elkies28.K28Z030.datum068.translatedRoot
  t2 := Elkies28.K28Z030.datum069.translatedRoot
  exponent := Elkies28.K28Z030.datum067.exponent
  root0 := Elkies28.K28Z030.datum067.root
  root1 := Elkies28.K28Z030.datum068.root
  root2 := Elkies28.K28Z030.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77484, by decide⟩ ⟨77485, by decide⟩ ⟨77486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146597) = [(77484, 2), (77485, 2), (77486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum067 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum068 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum069 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum067 (mem387 Elkies28.K28Z030.datum067 hm0) ⟨77484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum068 (mem387 Elkies28.K28Z030.datum068 hm1) ⟨77485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum069 (mem387 Elkies28.K28Z030.datum069 hm2) ⟨77486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146597

namespace Row146598
local instance : Fact (Nat.Prime 986147) := ⟨Elkies28.K28Z030.datum070.prime⟩
noncomputable def split : SplitData 986147 where
  t0 := Elkies28.K28Z030.datum070.translatedRoot
  t1 := Elkies28.K28Z030.datum071.translatedRoot
  t2 := Elkies28.K28Z030.datum072.translatedRoot
  exponent := Elkies28.K28Z030.datum070.exponent
  root0 := Elkies28.K28Z030.datum070.root
  root1 := Elkies28.K28Z030.datum071.root
  root2 := Elkies28.K28Z030.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77487, by decide⟩ ⟨77488, by decide⟩ ⟨77489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146598) = [(77487, 2), (77488, 2), (77489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum070 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum071 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum072 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum070 (mem387 Elkies28.K28Z030.datum070 hm0) ⟨77487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum071 (mem387 Elkies28.K28Z030.datum071 hm1) ⟨77488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum072 (mem387 Elkies28.K28Z030.datum072 hm2) ⟨77489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146598

namespace Row146599
local instance : Fact (Nat.Prime 986189) := ⟨Elkies28.K28Z030.datum075.prime⟩
noncomputable def split : SplitData 986189 where
  t0 := Elkies28.K28Z030.datum075.translatedRoot
  t1 := Elkies28.K28Z030.datum076.translatedRoot
  t2 := Elkies28.K28Z030.datum077.translatedRoot
  exponent := Elkies28.K28Z030.datum075.exponent
  root0 := Elkies28.K28Z030.datum075.root
  root1 := Elkies28.K28Z030.datum076.root
  root2 := Elkies28.K28Z030.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77492, by decide⟩ ⟨77493, by decide⟩ ⟨77494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146599) = [(77492, 2), (77493, 2), (77494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum075 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum076 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum077 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum075 (mem387 Elkies28.K28Z030.datum075 hm0) ⟨77492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum076 (mem387 Elkies28.K28Z030.datum076 hm1) ⟨77493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum077 (mem387 Elkies28.K28Z030.datum077 hm2) ⟨77494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146599

namespace Row146600
local instance : Fact (Nat.Prime 986287) := ⟨Elkies28.K28Z030.datum084.prime⟩
noncomputable def split : SplitData 986287 where
  t0 := Elkies28.K28Z030.datum084.translatedRoot
  t1 := Elkies28.K28Z030.datum085.translatedRoot
  t2 := Elkies28.K28Z030.datum086.translatedRoot
  exponent := Elkies28.K28Z030.datum084.exponent
  root0 := Elkies28.K28Z030.datum084.root
  root1 := Elkies28.K28Z030.datum085.root
  root2 := Elkies28.K28Z030.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77501, by decide⟩ ⟨77502, by decide⟩ ⟨77503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146600) = [(77501, 2), (77502, 2), (77503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum084 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum085 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum086 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum084 (mem387 Elkies28.K28Z030.datum084 hm0) ⟨77501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum085 (mem387 Elkies28.K28Z030.datum085 hm1) ⟨77502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum086 (mem387 Elkies28.K28Z030.datum086 hm2) ⟨77503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146600

namespace Row146601
local instance : Fact (Nat.Prime 986369) := ⟨Elkies28.K28Z030.datum088.prime⟩
noncomputable def split : SplitData 986369 where
  t0 := Elkies28.K28Z030.datum088.translatedRoot
  t1 := Elkies28.K28Z030.datum089.translatedRoot
  t2 := Elkies28.K28Z030.datum090.translatedRoot
  exponent := Elkies28.K28Z030.datum088.exponent
  root0 := Elkies28.K28Z030.datum088.root
  root1 := Elkies28.K28Z030.datum089.root
  root2 := Elkies28.K28Z030.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77505, by decide⟩ ⟨77506, by decide⟩ ⟨77507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146601) = [(77505, 2), (77506, 2), (77507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum088 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum089 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum090 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum088 (mem387 Elkies28.K28Z030.datum088 hm0) ⟨77505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum089 (mem387 Elkies28.K28Z030.datum089 hm1) ⟨77506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum090 (mem387 Elkies28.K28Z030.datum090 hm2) ⟨77507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146601

namespace Row146602
local instance : Fact (Nat.Prime 986471) := ⟨Elkies28.K28Z030.datum095.prime⟩
noncomputable def split : SplitData 986471 where
  t0 := Elkies28.K28Z030.datum095.translatedRoot
  t1 := Elkies28.K28Z030.datum096.translatedRoot
  t2 := Elkies28.K28Z030.datum097.translatedRoot
  exponent := Elkies28.K28Z030.datum095.exponent
  root0 := Elkies28.K28Z030.datum095.root
  root1 := Elkies28.K28Z030.datum096.root
  root2 := Elkies28.K28Z030.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77512, by decide⟩ ⟨77513, by decide⟩ ⟨77514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146602) = [(77512, 2), (77513, 2), (77514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum095 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum096 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum097 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum095 (mem387 Elkies28.K28Z030.datum095 hm0) ⟨77512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum096 (mem387 Elkies28.K28Z030.datum096 hm1) ⟨77513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum097 (mem387 Elkies28.K28Z030.datum097 hm2) ⟨77514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146602

namespace Row146603
local instance : Fact (Nat.Prime 986599) := ⟨Elkies28.K28Z030.datum105.prime⟩
noncomputable def split : SplitData 986599 where
  t0 := Elkies28.K28Z030.datum105.translatedRoot
  t1 := Elkies28.K28Z030.datum106.translatedRoot
  t2 := Elkies28.K28Z030.datum107.translatedRoot
  exponent := Elkies28.K28Z030.datum105.exponent
  root0 := Elkies28.K28Z030.datum105.root
  root1 := Elkies28.K28Z030.datum106.root
  root2 := Elkies28.K28Z030.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77522, by decide⟩ ⟨77523, by decide⟩ ⟨77524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146603) = [(77522, 2), (77523, 2), (77524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum105 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum106 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum107 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum105 (mem387 Elkies28.K28Z030.datum105 hm0) ⟨77522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum106 (mem387 Elkies28.K28Z030.datum106 hm1) ⟨77523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum107 (mem387 Elkies28.K28Z030.datum107 hm2) ⟨77524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146603

namespace Row146604
local instance : Fact (Nat.Prime 986633) := ⟨Elkies28.K28Z030.datum108.prime⟩
noncomputable def split : SplitData 986633 where
  t0 := Elkies28.K28Z030.datum108.translatedRoot
  t1 := Elkies28.K28Z030.datum109.translatedRoot
  t2 := Elkies28.K28Z030.datum110.translatedRoot
  exponent := Elkies28.K28Z030.datum108.exponent
  root0 := Elkies28.K28Z030.datum108.root
  root1 := Elkies28.K28Z030.datum109.root
  root2 := Elkies28.K28Z030.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77525, by decide⟩ ⟨77526, by decide⟩ ⟨77527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146604) = [(77525, 2), (77526, 2), (77527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum108 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum109 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum110 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum108 (mem387 Elkies28.K28Z030.datum108 hm0) ⟨77525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum109 (mem387 Elkies28.K28Z030.datum109 hm1) ⟨77526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum110 (mem387 Elkies28.K28Z030.datum110 hm2) ⟨77527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146604

namespace Row146605
local instance : Fact (Nat.Prime 986693) := ⟨Elkies28.K28Z030.datum113.prime⟩
noncomputable def split : SplitData 986693 where
  t0 := Elkies28.K28Z030.datum113.translatedRoot
  t1 := Elkies28.K28Z030.datum114.translatedRoot
  t2 := Elkies28.K28Z030.datum115.translatedRoot
  exponent := Elkies28.K28Z030.datum113.exponent
  root0 := Elkies28.K28Z030.datum113.root
  root1 := Elkies28.K28Z030.datum114.root
  root2 := Elkies28.K28Z030.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77530, by decide⟩ ⟨77531, by decide⟩ ⟨77532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146605) = [(77530, 2), (77531, 2), (77532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum113 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum114 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum115 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum113 (mem387 Elkies28.K28Z030.datum113 hm0) ⟨77530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum114 (mem387 Elkies28.K28Z030.datum114 hm1) ⟨77531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum115 (mem387 Elkies28.K28Z030.datum115 hm2) ⟨77532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146605

namespace Row146606
local instance : Fact (Nat.Prime 986759) := ⟨Elkies28.K28Z030.datum118.prime⟩
noncomputable def split : SplitData 986759 where
  t0 := Elkies28.K28Z030.datum118.translatedRoot
  t1 := Elkies28.K28Z030.datum119.translatedRoot
  t2 := Elkies28.K28Z030.datum120.translatedRoot
  exponent := Elkies28.K28Z030.datum118.exponent
  root0 := Elkies28.K28Z030.datum118.root
  root1 := Elkies28.K28Z030.datum119.root
  root2 := Elkies28.K28Z030.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77535, by decide⟩ ⟨77536, by decide⟩ ⟨77537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146606) = [(77535, 2), (77536, 2), (77537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum118 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum119 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum120 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum118 (mem387 Elkies28.K28Z030.datum118 hm0) ⟨77535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum119 (mem387 Elkies28.K28Z030.datum119 hm1) ⟨77536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum120 (mem387 Elkies28.K28Z030.datum120 hm2) ⟨77537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146606

namespace Row146607
local instance : Fact (Nat.Prime 986927) := ⟨Elkies28.K28Z030.datum128.prime⟩
noncomputable def split : SplitData 986927 where
  t0 := Elkies28.K28Z030.datum128.translatedRoot
  t1 := Elkies28.K28Z030.datum129.translatedRoot
  t2 := Elkies28.K28Z030.datum130.translatedRoot
  exponent := Elkies28.K28Z030.datum128.exponent
  root0 := Elkies28.K28Z030.datum128.root
  root1 := Elkies28.K28Z030.datum129.root
  root2 := Elkies28.K28Z030.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77545, by decide⟩ ⟨77546, by decide⟩ ⟨77547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146607) = [(77545, 2), (77546, 2), (77547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum128 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum129 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum130 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum128 (mem387 Elkies28.K28Z030.datum128 hm0) ⟨77545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum129 (mem387 Elkies28.K28Z030.datum129 hm1) ⟨77546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum130 (mem387 Elkies28.K28Z030.datum130 hm2) ⟨77547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146607

namespace Row146608
local instance : Fact (Nat.Prime 986983) := ⟨Elkies28.K28Z030.datum134.prime⟩
noncomputable def split : SplitData 986983 where
  t0 := Elkies28.K28Z030.datum134.translatedRoot
  t1 := Elkies28.K28Z030.datum135.translatedRoot
  t2 := Elkies28.K28Z030.datum136.translatedRoot
  exponent := Elkies28.K28Z030.datum134.exponent
  root0 := Elkies28.K28Z030.datum134.root
  root1 := Elkies28.K28Z030.datum135.root
  root2 := Elkies28.K28Z030.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77551, by decide⟩ ⟨77552, by decide⟩ ⟨77553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146608) = [(77551, 2), (77552, 2), (77553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum134 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum135 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum136 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum134 (mem387 Elkies28.K28Z030.datum134 hm0) ⟨77551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum135 (mem387 Elkies28.K28Z030.datum135 hm1) ⟨77552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum136 (mem387 Elkies28.K28Z030.datum136 hm2) ⟨77553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146608

namespace Row146609
local instance : Fact (Nat.Prime 986989) := ⟨Elkies28.K28Z030.datum137.prime⟩
noncomputable def split : SplitData 986989 where
  t0 := Elkies28.K28Z030.datum137.translatedRoot
  t1 := Elkies28.K28Z030.datum138.translatedRoot
  t2 := Elkies28.K28Z030.datum139.translatedRoot
  exponent := Elkies28.K28Z030.datum137.exponent
  root0 := Elkies28.K28Z030.datum137.root
  root1 := Elkies28.K28Z030.datum138.root
  root2 := Elkies28.K28Z030.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77554, by decide⟩ ⟨77555, by decide⟩ ⟨77556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146609) = [(77554, 2), (77555, 2), (77556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum137 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum138 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum139 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum137 (mem387 Elkies28.K28Z030.datum137 hm0) ⟨77554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum138 (mem387 Elkies28.K28Z030.datum138 hm1) ⟨77555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum139 (mem387 Elkies28.K28Z030.datum139 hm2) ⟨77556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146609

namespace Row146610
local instance : Fact (Nat.Prime 987101) := ⟨Elkies28.K28Z030.datum148.prime⟩
noncomputable def split : SplitData 987101 where
  t0 := Elkies28.K28Z030.datum148.translatedRoot
  t1 := Elkies28.K28Z030.datum149.translatedRoot
  t2 := Elkies28.K28Z030.datum150.translatedRoot
  exponent := Elkies28.K28Z030.datum148.exponent
  root0 := Elkies28.K28Z030.datum148.root
  root1 := Elkies28.K28Z030.datum149.root
  root2 := Elkies28.K28Z030.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77565, by decide⟩ ⟨77566, by decide⟩ ⟨77567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146610) = [(77565, 2), (77566, 2), (77567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum148 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum149 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum150 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum148 (mem387 Elkies28.K28Z030.datum148 hm0) ⟨77565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum149 (mem387 Elkies28.K28Z030.datum149 hm1) ⟨77566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum150 (mem387 Elkies28.K28Z030.datum150 hm2) ⟨77567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146610

namespace Row146611
local instance : Fact (Nat.Prime 987127) := ⟨Elkies28.K28Z030.datum151.prime⟩
noncomputable def split : SplitData 987127 where
  t0 := Elkies28.K28Z030.datum151.translatedRoot
  t1 := Elkies28.K28Z030.datum152.translatedRoot
  t2 := Elkies28.K28Z030.datum153.translatedRoot
  exponent := Elkies28.K28Z030.datum151.exponent
  root0 := Elkies28.K28Z030.datum151.root
  root1 := Elkies28.K28Z030.datum152.root
  root2 := Elkies28.K28Z030.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77568, by decide⟩ ⟨77569, by decide⟩ ⟨77570, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146611) = [(77568, 2), (77569, 2), (77570, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum151 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum152 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum153 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum151 (mem387 Elkies28.K28Z030.datum151 hm0) ⟨77568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum152 (mem387 Elkies28.K28Z030.datum152 hm1) ⟨77569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum153 (mem387 Elkies28.K28Z030.datum153 hm2) ⟨77570, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146611

namespace Row146612
local instance : Fact (Nat.Prime 987191) := ⟨Elkies28.K28Z030.datum154.prime⟩
noncomputable def split : SplitData 987191 where
  t0 := Elkies28.K28Z030.datum154.translatedRoot
  t1 := Elkies28.K28Z030.datum155.translatedRoot
  t2 := Elkies28.K28Z030.datum156.translatedRoot
  exponent := Elkies28.K28Z030.datum154.exponent
  root0 := Elkies28.K28Z030.datum154.root
  root1 := Elkies28.K28Z030.datum155.root
  root2 := Elkies28.K28Z030.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77571, by decide⟩ ⟨77572, by decide⟩ ⟨77573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146612) = [(77571, 2), (77572, 2), (77573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum154 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum155 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum156 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum154 (mem387 Elkies28.K28Z030.datum154 hm0) ⟨77571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum155 (mem387 Elkies28.K28Z030.datum155 hm1) ⟨77572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum156 (mem387 Elkies28.K28Z030.datum156 hm2) ⟨77573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146612

namespace Row146613
local instance : Fact (Nat.Prime 987353) := ⟨Elkies28.K28Z030.datum162.prime⟩
noncomputable def split : SplitData 987353 where
  t0 := Elkies28.K28Z030.datum162.translatedRoot
  t1 := Elkies28.K28Z030.datum163.translatedRoot
  t2 := Elkies28.K28Z030.datum164.translatedRoot
  exponent := Elkies28.K28Z030.datum162.exponent
  root0 := Elkies28.K28Z030.datum162.root
  root1 := Elkies28.K28Z030.datum163.root
  root2 := Elkies28.K28Z030.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77579, by decide⟩ ⟨77580, by decide⟩ ⟨77581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146613) = [(77579, 2), (77580, 2), (77581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum162 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum163 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum164 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum162 (mem387 Elkies28.K28Z030.datum162 hm0) ⟨77579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum163 (mem387 Elkies28.K28Z030.datum163 hm1) ⟨77580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum164 (mem387 Elkies28.K28Z030.datum164 hm2) ⟨77581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146613

namespace Row146614
local instance : Fact (Nat.Prime 987361) := ⟨Elkies28.K28Z030.datum165.prime⟩
noncomputable def split : SplitData 987361 where
  t0 := Elkies28.K28Z030.datum165.translatedRoot
  t1 := Elkies28.K28Z030.datum166.translatedRoot
  t2 := Elkies28.K28Z030.datum167.translatedRoot
  exponent := Elkies28.K28Z030.datum165.exponent
  root0 := Elkies28.K28Z030.datum165.root
  root1 := Elkies28.K28Z030.datum166.root
  root2 := Elkies28.K28Z030.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77582, by decide⟩ ⟨77583, by decide⟩ ⟨77584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146614) = [(77582, 2), (77583, 2), (77584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum165 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum166 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum167 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum165 (mem387 Elkies28.K28Z030.datum165 hm0) ⟨77582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum166 (mem387 Elkies28.K28Z030.datum166 hm1) ⟨77583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum167 (mem387 Elkies28.K28Z030.datum167 hm2) ⟨77584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146614

namespace Row146615
local instance : Fact (Nat.Prime 987383) := ⟨Elkies28.K28Z030.datum168.prime⟩
noncomputable def split : SplitData 987383 where
  t0 := Elkies28.K28Z030.datum168.translatedRoot
  t1 := Elkies28.K28Z030.datum169.translatedRoot
  t2 := Elkies28.K28Z030.datum170.translatedRoot
  exponent := Elkies28.K28Z030.datum168.exponent
  root0 := Elkies28.K28Z030.datum168.root
  root1 := Elkies28.K28Z030.datum169.root
  root2 := Elkies28.K28Z030.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77585, by decide⟩ ⟨77586, by decide⟩ ⟨77587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146615) = [(77585, 2), (77586, 2), (77587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum168 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum169 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum170 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum168 (mem387 Elkies28.K28Z030.datum168 hm0) ⟨77585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum169 (mem387 Elkies28.K28Z030.datum169 hm1) ⟨77586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum170 (mem387 Elkies28.K28Z030.datum170 hm2) ⟨77587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146615

namespace Row146616
local instance : Fact (Nat.Prime 987509) := ⟨Elkies28.K28Z030.datum175.prime⟩
noncomputable def split : SplitData 987509 where
  t0 := Elkies28.K28Z030.datum175.translatedRoot
  t1 := Elkies28.K28Z030.datum176.translatedRoot
  t2 := Elkies28.K28Z030.datum177.translatedRoot
  exponent := Elkies28.K28Z030.datum175.exponent
  root0 := Elkies28.K28Z030.datum175.root
  root1 := Elkies28.K28Z030.datum176.root
  root2 := Elkies28.K28Z030.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77592, by decide⟩ ⟨77593, by decide⟩ ⟨77594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146616) = [(77592, 2), (77593, 2), (77594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum175 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum176 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum177 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum175 (mem387 Elkies28.K28Z030.datum175 hm0) ⟨77592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum176 (mem387 Elkies28.K28Z030.datum176 hm1) ⟨77593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum177 (mem387 Elkies28.K28Z030.datum177 hm2) ⟨77594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146616

namespace Row146617
local instance : Fact (Nat.Prime 987607) := ⟨Elkies28.K28Z030.datum182.prime⟩
noncomputable def split : SplitData 987607 where
  t0 := Elkies28.K28Z030.datum182.translatedRoot
  t1 := Elkies28.K28Z030.datum183.translatedRoot
  t2 := Elkies28.K28Z030.datum184.translatedRoot
  exponent := Elkies28.K28Z030.datum182.exponent
  root0 := Elkies28.K28Z030.datum182.root
  root1 := Elkies28.K28Z030.datum183.root
  root2 := Elkies28.K28Z030.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77599, by decide⟩ ⟨77600, by decide⟩ ⟨77601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146617) = [(77599, 2), (77600, 2), (77601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum182 ∈ Elkies28.K28C387.rawData := by simp [Elkies28.K28C387.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum183 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum184 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum182 (mem387 Elkies28.K28Z030.datum182 hm0) ⟨77599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum183 (mem388 Elkies28.K28Z030.datum183 hm1) ⟨77600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum184 (mem388 Elkies28.K28Z030.datum184 hm2) ⟨77601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146617

namespace Row146618
local instance : Fact (Nat.Prime 987659) := ⟨Elkies28.K28Z030.datum186.prime⟩
noncomputable def split : SplitData 987659 where
  t0 := Elkies28.K28Z030.datum186.translatedRoot
  t1 := Elkies28.K28Z030.datum187.translatedRoot
  t2 := Elkies28.K28Z030.datum188.translatedRoot
  exponent := Elkies28.K28Z030.datum186.exponent
  root0 := Elkies28.K28Z030.datum186.root
  root1 := Elkies28.K28Z030.datum187.root
  root2 := Elkies28.K28Z030.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77603, by decide⟩ ⟨77604, by decide⟩ ⟨77605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146618) = [(77603, 2), (77604, 2), (77605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum186 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum187 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum188 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum186 (mem388 Elkies28.K28Z030.datum186 hm0) ⟨77603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum187 (mem388 Elkies28.K28Z030.datum187 hm1) ⟨77604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum188 (mem388 Elkies28.K28Z030.datum188 hm2) ⟨77605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146618

namespace Row146619
local instance : Fact (Nat.Prime 987821) := ⟨Elkies28.K28Z030.datum194.prime⟩
noncomputable def split : SplitData 987821 where
  t0 := Elkies28.K28Z030.datum194.translatedRoot
  t1 := Elkies28.K28Z030.datum195.translatedRoot
  t2 := Elkies28.K28Z030.datum196.translatedRoot
  exponent := Elkies28.K28Z030.datum194.exponent
  root0 := Elkies28.K28Z030.datum194.root
  root1 := Elkies28.K28Z030.datum195.root
  root2 := Elkies28.K28Z030.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77611, by decide⟩ ⟨77612, by decide⟩ ⟨77613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146619) = [(77611, 2), (77612, 2), (77613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum194 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum195 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum196 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum194 (mem388 Elkies28.K28Z030.datum194 hm0) ⟨77611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum195 (mem388 Elkies28.K28Z030.datum195 hm1) ⟨77612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum196 (mem388 Elkies28.K28Z030.datum196 hm2) ⟨77613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146619

namespace Row146620
local instance : Fact (Nat.Prime 987869) := ⟨Elkies28.K28Z030.datum197.prime⟩
noncomputable def split : SplitData 987869 where
  t0 := Elkies28.K28Z030.datum197.translatedRoot
  t1 := Elkies28.K28Z030.datum198.translatedRoot
  t2 := Elkies28.K28Z030.datum199.translatedRoot
  exponent := Elkies28.K28Z030.datum197.exponent
  root0 := Elkies28.K28Z030.datum197.root
  root1 := Elkies28.K28Z030.datum198.root
  root2 := Elkies28.K28Z030.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77614, by decide⟩ ⟨77615, by decide⟩ ⟨77616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146620) = [(77614, 2), (77615, 2), (77616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum197 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum198 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum199 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum197 (mem388 Elkies28.K28Z030.datum197 hm0) ⟨77614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum198 (mem388 Elkies28.K28Z030.datum198 hm1) ⟨77615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum199 (mem388 Elkies28.K28Z030.datum199 hm2) ⟨77616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146620

namespace Row146621
local instance : Fact (Nat.Prime 987929) := ⟨Elkies28.K28Z030.datum200.prime⟩
noncomputable def split : SplitData 987929 where
  t0 := Elkies28.K28Z030.datum200.translatedRoot
  t1 := Elkies28.K28Z030.datum201.translatedRoot
  t2 := Elkies28.K28Z030.datum202.translatedRoot
  exponent := Elkies28.K28Z030.datum200.exponent
  root0 := Elkies28.K28Z030.datum200.root
  root1 := Elkies28.K28Z030.datum201.root
  root2 := Elkies28.K28Z030.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77617, by decide⟩ ⟨77618, by decide⟩ ⟨77619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146621) = [(77617, 2), (77618, 2), (77619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum200 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum201 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum202 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum200 (mem388 Elkies28.K28Z030.datum200 hm0) ⟨77617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum201 (mem388 Elkies28.K28Z030.datum201 hm1) ⟨77618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum202 (mem388 Elkies28.K28Z030.datum202 hm2) ⟨77619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146621

namespace Row146622
local instance : Fact (Nat.Prime 987971) := ⟨Elkies28.K28Z030.datum204.prime⟩
noncomputable def split : SplitData 987971 where
  t0 := Elkies28.K28Z030.datum204.translatedRoot
  t1 := Elkies28.K28Z030.datum205.translatedRoot
  t2 := Elkies28.K28Z030.datum206.translatedRoot
  exponent := Elkies28.K28Z030.datum204.exponent
  root0 := Elkies28.K28Z030.datum204.root
  root1 := Elkies28.K28Z030.datum205.root
  root2 := Elkies28.K28Z030.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77621, by decide⟩ ⟨77622, by decide⟩ ⟨77623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146622) = [(77621, 2), (77622, 2), (77623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum204 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum205 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum206 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum204 (mem388 Elkies28.K28Z030.datum204 hm0) ⟨77621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum205 (mem388 Elkies28.K28Z030.datum205 hm1) ⟨77622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum206 (mem388 Elkies28.K28Z030.datum206 hm2) ⟨77623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146622

namespace Row146623
local instance : Fact (Nat.Prime 988093) := ⟨Elkies28.K28Z030.datum215.prime⟩
noncomputable def split : SplitData 988093 where
  t0 := Elkies28.K28Z030.datum215.translatedRoot
  t1 := Elkies28.K28Z030.datum216.translatedRoot
  t2 := Elkies28.K28Z030.datum217.translatedRoot
  exponent := Elkies28.K28Z030.datum215.exponent
  root0 := Elkies28.K28Z030.datum215.root
  root1 := Elkies28.K28Z030.datum216.root
  root2 := Elkies28.K28Z030.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77632, by decide⟩ ⟨77633, by decide⟩ ⟨77634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146623) = [(77632, 2), (77633, 2), (77634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum215 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum216 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum217 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum215 (mem388 Elkies28.K28Z030.datum215 hm0) ⟨77632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum216 (mem388 Elkies28.K28Z030.datum216 hm1) ⟨77633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum217 (mem388 Elkies28.K28Z030.datum217 hm2) ⟨77634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146623

namespace Row146624
local instance : Fact (Nat.Prime 988511) := ⟨Elkies28.K28Z030.datum232.prime⟩
noncomputable def split : SplitData 988511 where
  t0 := Elkies28.K28Z030.datum232.translatedRoot
  t1 := Elkies28.K28Z030.datum233.translatedRoot
  t2 := Elkies28.K28Z030.datum234.translatedRoot
  exponent := Elkies28.K28Z030.datum232.exponent
  root0 := Elkies28.K28Z030.datum232.root
  root1 := Elkies28.K28Z030.datum233.root
  root2 := Elkies28.K28Z030.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77649, by decide⟩ ⟨77650, by decide⟩ ⟨77651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146624) = [(77649, 2), (77650, 2), (77651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum232 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum233 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum234 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum232 (mem388 Elkies28.K28Z030.datum232 hm0) ⟨77649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum233 (mem388 Elkies28.K28Z030.datum233 hm1) ⟨77650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum234 (mem388 Elkies28.K28Z030.datum234 hm2) ⟨77651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146624

namespace Row146625
local instance : Fact (Nat.Prime 988579) := ⟨Elkies28.K28Z030.datum236.prime⟩
noncomputable def split : SplitData 988579 where
  t0 := Elkies28.K28Z030.datum236.translatedRoot
  t1 := Elkies28.K28Z030.datum237.translatedRoot
  t2 := Elkies28.K28Z030.datum238.translatedRoot
  exponent := Elkies28.K28Z030.datum236.exponent
  root0 := Elkies28.K28Z030.datum236.root
  root1 := Elkies28.K28Z030.datum237.root
  root2 := Elkies28.K28Z030.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77653, by decide⟩ ⟨77654, by decide⟩ ⟨77655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146625) = [(77653, 2), (77654, 2), (77655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum236 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum237 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum238 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum236 (mem388 Elkies28.K28Z030.datum236 hm0) ⟨77653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum237 (mem388 Elkies28.K28Z030.datum237 hm1) ⟨77654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum238 (mem388 Elkies28.K28Z030.datum238 hm2) ⟨77655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146625

namespace Row146626
local instance : Fact (Nat.Prime 988661) := ⟨Elkies28.K28Z030.datum242.prime⟩
noncomputable def split : SplitData 988661 where
  t0 := Elkies28.K28Z030.datum242.translatedRoot
  t1 := Elkies28.K28Z030.datum243.translatedRoot
  t2 := Elkies28.K28Z030.datum244.translatedRoot
  exponent := Elkies28.K28Z030.datum242.exponent
  root0 := Elkies28.K28Z030.datum242.root
  root1 := Elkies28.K28Z030.datum243.root
  root2 := Elkies28.K28Z030.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77659, by decide⟩ ⟨77660, by decide⟩ ⟨77661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146626) = [(77659, 2), (77660, 2), (77661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum242 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum243 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum244 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum242 (mem388 Elkies28.K28Z030.datum242 hm0) ⟨77659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum243 (mem388 Elkies28.K28Z030.datum243 hm1) ⟨77660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum244 (mem388 Elkies28.K28Z030.datum244 hm2) ⟨77661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146626

namespace Row146627
local instance : Fact (Nat.Prime 988693) := ⟨Elkies28.K28Z030.datum246.prime⟩
noncomputable def split : SplitData 988693 where
  t0 := Elkies28.K28Z030.datum246.translatedRoot
  t1 := Elkies28.K28Z030.datum247.translatedRoot
  t2 := Elkies28.K28Z030.datum248.translatedRoot
  exponent := Elkies28.K28Z030.datum246.exponent
  root0 := Elkies28.K28Z030.datum246.root
  root1 := Elkies28.K28Z030.datum247.root
  root2 := Elkies28.K28Z030.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77663, by decide⟩ ⟨77664, by decide⟩ ⟨77665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146627) = [(77663, 2), (77664, 2), (77665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum246 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum247 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum248 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum246 (mem388 Elkies28.K28Z030.datum246 hm0) ⟨77663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum247 (mem388 Elkies28.K28Z030.datum247 hm1) ⟨77664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum248 (mem388 Elkies28.K28Z030.datum248 hm2) ⟨77665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146627

namespace Row146628
local instance : Fact (Nat.Prime 988733) := ⟨Elkies28.K28Z030.datum250.prime⟩
noncomputable def split : SplitData 988733 where
  t0 := Elkies28.K28Z030.datum250.translatedRoot
  t1 := Elkies28.K28Z030.datum251.translatedRoot
  t2 := Elkies28.K28Z030.datum252.translatedRoot
  exponent := Elkies28.K28Z030.datum250.exponent
  root0 := Elkies28.K28Z030.datum250.root
  root1 := Elkies28.K28Z030.datum251.root
  root2 := Elkies28.K28Z030.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77667, by decide⟩ ⟨77668, by decide⟩ ⟨77669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146628) = [(77667, 2), (77668, 2), (77669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum250 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum251 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum252 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum250 (mem388 Elkies28.K28Z030.datum250 hm0) ⟨77667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum251 (mem388 Elkies28.K28Z030.datum251 hm1) ⟨77668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum252 (mem388 Elkies28.K28Z030.datum252 hm2) ⟨77669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146628

namespace Row146629
local instance : Fact (Nat.Prime 988909) := ⟨Elkies28.K28Z030.datum260.prime⟩
noncomputable def split : SplitData 988909 where
  t0 := Elkies28.K28Z030.datum260.translatedRoot
  t1 := Elkies28.K28Z030.datum261.translatedRoot
  t2 := Elkies28.K28Z030.datum262.translatedRoot
  exponent := Elkies28.K28Z030.datum260.exponent
  root0 := Elkies28.K28Z030.datum260.root
  root1 := Elkies28.K28Z030.datum261.root
  root2 := Elkies28.K28Z030.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77677, by decide⟩ ⟨77678, by decide⟩ ⟨77679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146629) = [(77677, 2), (77678, 2), (77679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum260 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum261 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum262 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum260 (mem388 Elkies28.K28Z030.datum260 hm0) ⟨77677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum261 (mem388 Elkies28.K28Z030.datum261 hm1) ⟨77678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum262 (mem388 Elkies28.K28Z030.datum262 hm2) ⟨77679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146629

namespace Row146630
local instance : Fact (Nat.Prime 988937) := ⟨Elkies28.K28Z030.datum263.prime⟩
noncomputable def split : SplitData 988937 where
  t0 := Elkies28.K28Z030.datum263.translatedRoot
  t1 := Elkies28.K28Z030.datum264.translatedRoot
  t2 := Elkies28.K28Z030.datum265.translatedRoot
  exponent := Elkies28.K28Z030.datum263.exponent
  root0 := Elkies28.K28Z030.datum263.root
  root1 := Elkies28.K28Z030.datum264.root
  root2 := Elkies28.K28Z030.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77680, by decide⟩ ⟨77681, by decide⟩ ⟨77682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146630) = [(77680, 2), (77681, 2), (77682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum263 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum264 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum265 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum263 (mem388 Elkies28.K28Z030.datum263 hm0) ⟨77680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum264 (mem388 Elkies28.K28Z030.datum264 hm1) ⟨77681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum265 (mem388 Elkies28.K28Z030.datum265 hm2) ⟨77682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146630

namespace Row146631
local instance : Fact (Nat.Prime 989059) := ⟨Elkies28.K28Z030.datum269.prime⟩
noncomputable def split : SplitData 989059 where
  t0 := Elkies28.K28Z030.datum269.translatedRoot
  t1 := Elkies28.K28Z030.datum270.translatedRoot
  t2 := Elkies28.K28Z030.datum271.translatedRoot
  exponent := Elkies28.K28Z030.datum269.exponent
  root0 := Elkies28.K28Z030.datum269.root
  root1 := Elkies28.K28Z030.datum270.root
  root2 := Elkies28.K28Z030.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77686, by decide⟩ ⟨77687, by decide⟩ ⟨77688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146631) = [(77686, 2), (77687, 2), (77688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum269 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum270 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum271 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum269 (mem388 Elkies28.K28Z030.datum269 hm0) ⟨77686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum270 (mem388 Elkies28.K28Z030.datum270 hm1) ⟨77687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum271 (mem388 Elkies28.K28Z030.datum271 hm2) ⟨77688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146631

namespace Row146632
local instance : Fact (Nat.Prime 989173) := ⟨Elkies28.K28Z030.datum274.prime⟩
noncomputable def split : SplitData 989173 where
  t0 := Elkies28.K28Z030.datum274.translatedRoot
  t1 := Elkies28.K28Z030.datum275.translatedRoot
  t2 := Elkies28.K28Z030.datum276.translatedRoot
  exponent := Elkies28.K28Z030.datum274.exponent
  root0 := Elkies28.K28Z030.datum274.root
  root1 := Elkies28.K28Z030.datum275.root
  root2 := Elkies28.K28Z030.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77691, by decide⟩ ⟨77692, by decide⟩ ⟨77693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146632) = [(77691, 2), (77692, 2), (77693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum274 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum275 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum276 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum274 (mem388 Elkies28.K28Z030.datum274 hm0) ⟨77691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum275 (mem388 Elkies28.K28Z030.datum275 hm1) ⟨77692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum276 (mem388 Elkies28.K28Z030.datum276 hm2) ⟨77693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146632

namespace Row146633
local instance : Fact (Nat.Prime 989249) := ⟨Elkies28.K28Z030.datum279.prime⟩
noncomputable def split : SplitData 989249 where
  t0 := Elkies28.K28Z030.datum279.translatedRoot
  t1 := Elkies28.K28Z030.datum280.translatedRoot
  t2 := Elkies28.K28Z030.datum281.translatedRoot
  exponent := Elkies28.K28Z030.datum279.exponent
  root0 := Elkies28.K28Z030.datum279.root
  root1 := Elkies28.K28Z030.datum280.root
  root2 := Elkies28.K28Z030.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77696, by decide⟩ ⟨77697, by decide⟩ ⟨77698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146633) = [(77696, 2), (77697, 2), (77698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum279 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum280 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum281 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum279 (mem388 Elkies28.K28Z030.datum279 hm0) ⟨77696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum280 (mem388 Elkies28.K28Z030.datum280 hm1) ⟨77697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum281 (mem388 Elkies28.K28Z030.datum281 hm2) ⟨77698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146633

namespace Row146634
local instance : Fact (Nat.Prime 989309) := ⟨Elkies28.K28Z030.datum284.prime⟩
noncomputable def split : SplitData 989309 where
  t0 := Elkies28.K28Z030.datum284.translatedRoot
  t1 := Elkies28.K28Z030.datum285.translatedRoot
  t2 := Elkies28.K28Z030.datum286.translatedRoot
  exponent := Elkies28.K28Z030.datum284.exponent
  root0 := Elkies28.K28Z030.datum284.root
  root1 := Elkies28.K28Z030.datum285.root
  root2 := Elkies28.K28Z030.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77701, by decide⟩ ⟨77702, by decide⟩ ⟨77703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146634) = [(77701, 2), (77702, 2), (77703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum284 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum285 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum286 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum284 (mem388 Elkies28.K28Z030.datum284 hm0) ⟨77701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum285 (mem388 Elkies28.K28Z030.datum285 hm1) ⟨77702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum286 (mem388 Elkies28.K28Z030.datum286 hm2) ⟨77703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146634

namespace Row146635
local instance : Fact (Nat.Prime 989327) := ⟨Elkies28.K28Z030.datum288.prime⟩
noncomputable def split : SplitData 989327 where
  t0 := Elkies28.K28Z030.datum288.translatedRoot
  t1 := Elkies28.K28Z030.datum289.translatedRoot
  t2 := Elkies28.K28Z030.datum290.translatedRoot
  exponent := Elkies28.K28Z030.datum288.exponent
  root0 := Elkies28.K28Z030.datum288.root
  root1 := Elkies28.K28Z030.datum289.root
  root2 := Elkies28.K28Z030.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77705, by decide⟩ ⟨77706, by decide⟩ ⟨77707, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146635) = [(77705, 2), (77706, 2), (77707, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum288 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum289 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum290 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum288 (mem388 Elkies28.K28Z030.datum288 hm0) ⟨77705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum289 (mem388 Elkies28.K28Z030.datum289 hm1) ⟨77706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum290 (mem388 Elkies28.K28Z030.datum290 hm2) ⟨77707, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146635

namespace Row146636
local instance : Fact (Nat.Prime 989381) := ⟨Elkies28.K28Z030.datum293.prime⟩
noncomputable def split : SplitData 989381 where
  t0 := Elkies28.K28Z030.datum293.translatedRoot
  t1 := Elkies28.K28Z030.datum294.translatedRoot
  t2 := Elkies28.K28Z030.datum295.translatedRoot
  exponent := Elkies28.K28Z030.datum293.exponent
  root0 := Elkies28.K28Z030.datum293.root
  root1 := Elkies28.K28Z030.datum294.root
  root2 := Elkies28.K28Z030.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77710, by decide⟩ ⟨77711, by decide⟩ ⟨77712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146636) = [(77710, 2), (77711, 2), (77712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum293 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum294 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum295 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum293 (mem388 Elkies28.K28Z030.datum293 hm0) ⟨77710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum294 (mem388 Elkies28.K28Z030.datum294 hm1) ⟨77711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum295 (mem388 Elkies28.K28Z030.datum295 hm2) ⟨77712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146636

namespace Row146637
local instance : Fact (Nat.Prime 989411) := ⟨Elkies28.K28Z030.datum296.prime⟩
noncomputable def split : SplitData 989411 where
  t0 := Elkies28.K28Z030.datum296.translatedRoot
  t1 := Elkies28.K28Z030.datum297.translatedRoot
  t2 := Elkies28.K28Z030.datum298.translatedRoot
  exponent := Elkies28.K28Z030.datum296.exponent
  root0 := Elkies28.K28Z030.datum296.root
  root1 := Elkies28.K28Z030.datum297.root
  root2 := Elkies28.K28Z030.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77713, by decide⟩ ⟨77714, by decide⟩ ⟨77715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146637) = [(77713, 2), (77714, 2), (77715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum296 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum297 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum298 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum296 (mem388 Elkies28.K28Z030.datum296 hm0) ⟨77713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum297 (mem388 Elkies28.K28Z030.datum297 hm1) ⟨77714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum298 (mem388 Elkies28.K28Z030.datum298 hm2) ⟨77715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146637

namespace Row146638
local instance : Fact (Nat.Prime 989467) := ⟨Elkies28.K28Z030.datum302.prime⟩
noncomputable def split : SplitData 989467 where
  t0 := Elkies28.K28Z030.datum302.translatedRoot
  t1 := Elkies28.K28Z030.datum303.translatedRoot
  t2 := Elkies28.K28Z030.datum304.translatedRoot
  exponent := Elkies28.K28Z030.datum302.exponent
  root0 := Elkies28.K28Z030.datum302.root
  root1 := Elkies28.K28Z030.datum303.root
  root2 := Elkies28.K28Z030.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77719, by decide⟩ ⟨77720, by decide⟩ ⟨77721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146638) = [(77719, 2), (77720, 2), (77721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum302 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum303 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum304 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum302 (mem388 Elkies28.K28Z030.datum302 hm0) ⟨77719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum303 (mem388 Elkies28.K28Z030.datum303 hm1) ⟨77720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum304 (mem388 Elkies28.K28Z030.datum304 hm2) ⟨77721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146638

namespace Row146639
local instance : Fact (Nat.Prime 989557) := ⟨Elkies28.K28Z030.datum307.prime⟩
noncomputable def split : SplitData 989557 where
  t0 := Elkies28.K28Z030.datum307.translatedRoot
  t1 := Elkies28.K28Z030.datum308.translatedRoot
  t2 := Elkies28.K28Z030.datum309.translatedRoot
  exponent := Elkies28.K28Z030.datum307.exponent
  root0 := Elkies28.K28Z030.datum307.root
  root1 := Elkies28.K28Z030.datum308.root
  root2 := Elkies28.K28Z030.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77724, by decide⟩ ⟨77725, by decide⟩ ⟨77726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146639) = [(77724, 2), (77725, 2), (77726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum307 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum308 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum309 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum307 (mem388 Elkies28.K28Z030.datum307 hm0) ⟨77724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum308 (mem388 Elkies28.K28Z030.datum308 hm1) ⟨77725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum309 (mem388 Elkies28.K28Z030.datum309 hm2) ⟨77726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146639

namespace Row146640
local instance : Fact (Nat.Prime 989561) := ⟨Elkies28.K28Z030.datum310.prime⟩
noncomputable def split : SplitData 989561 where
  t0 := Elkies28.K28Z030.datum310.translatedRoot
  t1 := Elkies28.K28Z030.datum311.translatedRoot
  t2 := Elkies28.K28Z030.datum312.translatedRoot
  exponent := Elkies28.K28Z030.datum310.exponent
  root0 := Elkies28.K28Z030.datum310.root
  root1 := Elkies28.K28Z030.datum311.root
  root2 := Elkies28.K28Z030.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77727, by decide⟩ ⟨77728, by decide⟩ ⟨77729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146640) = [(77727, 2), (77728, 2), (77729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum310 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum311 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum312 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum310 (mem388 Elkies28.K28Z030.datum310 hm0) ⟨77727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum311 (mem388 Elkies28.K28Z030.datum311 hm1) ⟨77728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum312 (mem388 Elkies28.K28Z030.datum312 hm2) ⟨77729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146640

namespace Row146641
local instance : Fact (Nat.Prime 989887) := ⟨Elkies28.K28Z030.datum328.prime⟩
noncomputable def split : SplitData 989887 where
  t0 := Elkies28.K28Z030.datum328.translatedRoot
  t1 := Elkies28.K28Z030.datum329.translatedRoot
  t2 := Elkies28.K28Z030.datum330.translatedRoot
  exponent := Elkies28.K28Z030.datum328.exponent
  root0 := Elkies28.K28Z030.datum328.root
  root1 := Elkies28.K28Z030.datum329.root
  root2 := Elkies28.K28Z030.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77745, by decide⟩ ⟨77746, by decide⟩ ⟨77747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146641) = [(77745, 2), (77746, 2), (77747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum328 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum329 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum330 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum328 (mem388 Elkies28.K28Z030.datum328 hm0) ⟨77745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum329 (mem388 Elkies28.K28Z030.datum329 hm1) ⟨77746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum330 (mem388 Elkies28.K28Z030.datum330 hm2) ⟨77747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146641

namespace Row146642
local instance : Fact (Nat.Prime 989917) := ⟨Elkies28.K28Z030.datum331.prime⟩
noncomputable def split : SplitData 989917 where
  t0 := Elkies28.K28Z030.datum331.translatedRoot
  t1 := Elkies28.K28Z030.datum332.translatedRoot
  t2 := Elkies28.K28Z030.datum333.translatedRoot
  exponent := Elkies28.K28Z030.datum331.exponent
  root0 := Elkies28.K28Z030.datum331.root
  root1 := Elkies28.K28Z030.datum332.root
  root2 := Elkies28.K28Z030.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77748, by decide⟩ ⟨77749, by decide⟩ ⟨77750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146642) = [(77748, 2), (77749, 2), (77750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum331 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum332 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum333 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum331 (mem388 Elkies28.K28Z030.datum331 hm0) ⟨77748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum332 (mem388 Elkies28.K28Z030.datum332 hm1) ⟨77749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum333 (mem388 Elkies28.K28Z030.datum333 hm2) ⟨77750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146642

namespace Row146643
local instance : Fact (Nat.Prime 989939) := ⟨Elkies28.K28Z030.datum335.prime⟩
noncomputable def split : SplitData 989939 where
  t0 := Elkies28.K28Z030.datum335.translatedRoot
  t1 := Elkies28.K28Z030.datum336.translatedRoot
  t2 := Elkies28.K28Z030.datum337.translatedRoot
  exponent := Elkies28.K28Z030.datum335.exponent
  root0 := Elkies28.K28Z030.datum335.root
  root1 := Elkies28.K28Z030.datum336.root
  root2 := Elkies28.K28Z030.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77752, by decide⟩ ⟨77753, by decide⟩ ⟨77754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146643) = [(77752, 2), (77753, 2), (77754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum335 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum336 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum337 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum335 (mem388 Elkies28.K28Z030.datum335 hm0) ⟨77752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum336 (mem388 Elkies28.K28Z030.datum336 hm1) ⟨77753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum337 (mem388 Elkies28.K28Z030.datum337 hm2) ⟨77754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146643

namespace Row146644
local instance : Fact (Nat.Prime 989999) := ⟨Elkies28.K28Z030.datum340.prime⟩
noncomputable def split : SplitData 989999 where
  t0 := Elkies28.K28Z030.datum340.translatedRoot
  t1 := Elkies28.K28Z030.datum341.translatedRoot
  t2 := Elkies28.K28Z030.datum342.translatedRoot
  exponent := Elkies28.K28Z030.datum340.exponent
  root0 := Elkies28.K28Z030.datum340.root
  root1 := Elkies28.K28Z030.datum341.root
  root2 := Elkies28.K28Z030.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77757, by decide⟩ ⟨77758, by decide⟩ ⟨77759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146644) = [(77757, 2), (77758, 2), (77759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum340 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum341 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum342 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum340 (mem388 Elkies28.K28Z030.datum340 hm0) ⟨77757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum341 (mem388 Elkies28.K28Z030.datum341 hm1) ⟨77758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum342 (mem388 Elkies28.K28Z030.datum342 hm2) ⟨77759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146644

namespace Row146645
local instance : Fact (Nat.Prime 990151) := ⟨Elkies28.K28Z030.datum346.prime⟩
noncomputable def split : SplitData 990151 where
  t0 := Elkies28.K28Z030.datum346.translatedRoot
  t1 := Elkies28.K28Z030.datum347.translatedRoot
  t2 := Elkies28.K28Z030.datum348.translatedRoot
  exponent := Elkies28.K28Z030.datum346.exponent
  root0 := Elkies28.K28Z030.datum346.root
  root1 := Elkies28.K28Z030.datum347.root
  root2 := Elkies28.K28Z030.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77763, by decide⟩ ⟨77764, by decide⟩ ⟨77765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146645) = [(77763, 2), (77764, 2), (77765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum346 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum347 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum348 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum346 (mem388 Elkies28.K28Z030.datum346 hm0) ⟨77763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum347 (mem388 Elkies28.K28Z030.datum347 hm1) ⟨77764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum348 (mem388 Elkies28.K28Z030.datum348 hm2) ⟨77765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146645

namespace Row146646
local instance : Fact (Nat.Prime 990211) := ⟨Elkies28.K28Z030.datum352.prime⟩
noncomputable def split : SplitData 990211 where
  t0 := Elkies28.K28Z030.datum352.translatedRoot
  t1 := Elkies28.K28Z030.datum353.translatedRoot
  t2 := Elkies28.K28Z030.datum354.translatedRoot
  exponent := Elkies28.K28Z030.datum352.exponent
  root0 := Elkies28.K28Z030.datum352.root
  root1 := Elkies28.K28Z030.datum353.root
  root2 := Elkies28.K28Z030.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77769, by decide⟩ ⟨77770, by decide⟩ ⟨77771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146646) = [(77769, 2), (77770, 2), (77771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum352 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum353 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum354 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum352 (mem388 Elkies28.K28Z030.datum352 hm0) ⟨77769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum353 (mem388 Elkies28.K28Z030.datum353 hm1) ⟨77770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum354 (mem388 Elkies28.K28Z030.datum354 hm2) ⟨77771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146646

namespace Row146647
local instance : Fact (Nat.Prime 990313) := ⟨Elkies28.K28Z030.datum359.prime⟩
noncomputable def split : SplitData 990313 where
  t0 := Elkies28.K28Z030.datum359.translatedRoot
  t1 := Elkies28.K28Z030.datum360.translatedRoot
  t2 := Elkies28.K28Z030.datum361.translatedRoot
  exponent := Elkies28.K28Z030.datum359.exponent
  root0 := Elkies28.K28Z030.datum359.root
  root1 := Elkies28.K28Z030.datum360.root
  root2 := Elkies28.K28Z030.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨77776, by decide⟩ ⟨77777, by decide⟩ ⟨77778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146647) = [(77776, 2), (77777, 2), (77778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum359 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum360 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum361 ∈ Elkies28.K28C388.rawData := by simp [Elkies28.K28C388.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z030.datum359 (mem388 Elkies28.K28Z030.datum359 hm0) ⟨77776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum360 (mem388 Elkies28.K28Z030.datum360 hm1) ⟨77777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z030.datum361 (mem388 Elkies28.K28Z030.datum361 hm2) ⟨77778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146647

def part000 : List (Fin 149155) := [rowFin 146548, rowFin 146549, rowFin 146550, rowFin 146551, rowFin 146552, rowFin 146553, rowFin 146554, rowFin 146555, rowFin 146556, rowFin 146557]

def part001 : List (Fin 149155) := [rowFin 146558, rowFin 146559, rowFin 146560, rowFin 146561, rowFin 146562, rowFin 146563, rowFin 146564, rowFin 146565, rowFin 146566, rowFin 146567]

def part002 : List (Fin 149155) := [rowFin 146568, rowFin 146569, rowFin 146570, rowFin 146571, rowFin 146572, rowFin 146573, rowFin 146574, rowFin 146575, rowFin 146576, rowFin 146577]

def part003 : List (Fin 149155) := [rowFin 146578, rowFin 146579, rowFin 146580, rowFin 146581, rowFin 146582, rowFin 146583, rowFin 146584, rowFin 146585, rowFin 146586, rowFin 146587]

def part004 : List (Fin 149155) := [rowFin 146588, rowFin 146589, rowFin 146590, rowFin 146591, rowFin 146592, rowFin 146593, rowFin 146594, rowFin 146595, rowFin 146596, rowFin 146597]

def part005 : List (Fin 149155) := [rowFin 146598, rowFin 146599, rowFin 146600, rowFin 146601, rowFin 146602, rowFin 146603, rowFin 146604, rowFin 146605, rowFin 146606, rowFin 146607]

def part006 : List (Fin 149155) := [rowFin 146608, rowFin 146609, rowFin 146610, rowFin 146611, rowFin 146612, rowFin 146613, rowFin 146614, rowFin 146615, rowFin 146616, rowFin 146617]

def part007 : List (Fin 149155) := [rowFin 146618, rowFin 146619, rowFin 146620, rowFin 146621, rowFin 146622, rowFin 146623, rowFin 146624, rowFin 146625, rowFin 146626, rowFin 146627]

def part008 : List (Fin 149155) := [rowFin 146628, rowFin 146629, rowFin 146630, rowFin 146631, rowFin 146632, rowFin 146633, rowFin 146634, rowFin 146635, rowFin 146636, rowFin 146637]

def part009 : List (Fin 149155) := [rowFin 146638, rowFin 146639, rowFin 146640, rowFin 146641, rowFin 146642, rowFin 146643, rowFin 146644, rowFin 146645, rowFin 146646, rowFin 146647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146548.done (And.intro Row146549.done (And.intro Row146550.done (And.intro Row146551.done (And.intro Row146552.done (And.intro Row146553.done (And.intro Row146554.done (And.intro Row146555.done (And.intro Row146556.done (Row146557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146558.done (And.intro Row146559.done (And.intro Row146560.done (And.intro Row146561.done (And.intro Row146562.done (And.intro Row146563.done (And.intro Row146564.done (And.intro Row146565.done (And.intro Row146566.done (Row146567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146568.done (And.intro Row146569.done (And.intro Row146570.done (And.intro Row146571.done (And.intro Row146572.done (And.intro Row146573.done (And.intro Row146574.done (And.intro Row146575.done (And.intro Row146576.done (Row146577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146578.done (And.intro Row146579.done (And.intro Row146580.done (And.intro Row146581.done (And.intro Row146582.done (And.intro Row146583.done (And.intro Row146584.done (And.intro Row146585.done (And.intro Row146586.done (Row146587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146588.done (And.intro Row146589.done (And.intro Row146590.done (And.intro Row146591.done (And.intro Row146592.done (And.intro Row146593.done (And.intro Row146594.done (And.intro Row146595.done (And.intro Row146596.done (Row146597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146598.done (And.intro Row146599.done (And.intro Row146600.done (And.intro Row146601.done (And.intro Row146602.done (And.intro Row146603.done (And.intro Row146604.done (And.intro Row146605.done (And.intro Row146606.done (Row146607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146608.done (And.intro Row146609.done (And.intro Row146610.done (And.intro Row146611.done (And.intro Row146612.done (And.intro Row146613.done (And.intro Row146614.done (And.intro Row146615.done (And.intro Row146616.done (Row146617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146618.done (And.intro Row146619.done (And.intro Row146620.done (And.intro Row146621.done (And.intro Row146622.done (And.intro Row146623.done (And.intro Row146624.done (And.intro Row146625.done (And.intro Row146626.done (Row146627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146628.done (And.intro Row146629.done (And.intro Row146630.done (And.intro Row146631.done (And.intro Row146632.done (And.intro Row146633.done (And.intro Row146634.done (And.intro Row146635.done (And.intro Row146636.done (Row146637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146638.done (And.intro Row146639.done (And.intro Row146640.done (And.intro Row146641.done (And.intro Row146642.done (And.intro Row146643.done (And.intro Row146644.done (And.intro Row146645.done (And.intro Row146646.done (Row146647.done)))))))))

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
end Elkies28.ScalarShards.G130
