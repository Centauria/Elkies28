import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R008
import roots.K28R009
import roots.K28R010
import roots.K28R011

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G003
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem008 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C008.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))))

private lemma mem009 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C009.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))

private lemma mem010 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C010.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private lemma mem011 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C011.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem012 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C012.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N001.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row133945
local instance : Fact (Nat.Prime 15361) := ⟨Elkies28.K28R008.datum173.prime⟩
noncomputable def split : SplitData 15361 where
  t0 := Elkies28.K28R008.datum173.translatedRoot
  t1 := Elkies28.K28R008.datum174.translatedRoot
  t2 := Elkies28.K28R008.datum175.translatedRoot
  exponent := Elkies28.K28R008.datum173.exponent
  root0 := Elkies28.K28R008.datum173.root
  root1 := Elkies28.K28R008.datum174.root
  root2 := Elkies28.K28R008.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1788, by decide⟩ ⟨1789, by decide⟩ ⟨1790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133945) = [(1788, 2), (1789, 2), (1790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum173 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum174 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum175 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum173 (mem008 Elkies28.K28R008.datum173 hm0) ⟨1788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum174 (mem008 Elkies28.K28R008.datum174 hm1) ⟨1789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum175 (mem008 Elkies28.K28R008.datum175 hm2) ⟨1790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133945

namespace Row133946
local instance : Fact (Nat.Prime 15413) := ⟨Elkies28.K28R008.datum178.prime⟩
noncomputable def split : SplitData 15413 where
  t0 := Elkies28.K28R008.datum178.translatedRoot
  t1 := Elkies28.K28R008.datum179.translatedRoot
  t2 := Elkies28.K28R008.datum180.translatedRoot
  exponent := Elkies28.K28R008.datum178.exponent
  root0 := Elkies28.K28R008.datum178.root
  root1 := Elkies28.K28R008.datum179.root
  root2 := Elkies28.K28R008.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1793, by decide⟩ ⟨1794, by decide⟩ ⟨1795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133946) = [(1793, 2), (1794, 2), (1795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum178 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum179 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum180 ∈ Elkies28.K28C008.rawData := by simp [Elkies28.K28C008.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum178 (mem008 Elkies28.K28R008.datum178 hm0) ⟨1793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum179 (mem008 Elkies28.K28R008.datum179 hm1) ⟨1794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum180 (mem008 Elkies28.K28R008.datum180 hm2) ⟨1795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133946

namespace Row133947
local instance : Fact (Nat.Prime 15527) := ⟨Elkies28.K28R008.datum188.prime⟩
noncomputable def split : SplitData 15527 where
  t0 := Elkies28.K28R008.datum188.translatedRoot
  t1 := Elkies28.K28R008.datum189.translatedRoot
  t2 := Elkies28.K28R008.datum190.translatedRoot
  exponent := Elkies28.K28R008.datum188.exponent
  root0 := Elkies28.K28R008.datum188.root
  root1 := Elkies28.K28R008.datum189.root
  root2 := Elkies28.K28R008.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1803, by decide⟩ ⟨1804, by decide⟩ ⟨1805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133947) = [(1803, 2), (1804, 2), (1805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum188 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum189 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum190 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R008.datum188 (mem009 Elkies28.K28R008.datum188 hm0) ⟨1803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum189 (mem009 Elkies28.K28R008.datum189 hm1) ⟨1804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R008.datum190 (mem009 Elkies28.K28R008.datum190 hm2) ⟨1805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133947

namespace Row133948
local instance : Fact (Nat.Prime 15727) := ⟨Elkies28.K28R009.datum004.prime⟩
noncomputable def split : SplitData 15727 where
  t0 := Elkies28.K28R009.datum004.translatedRoot
  t1 := Elkies28.K28R009.datum005.translatedRoot
  t2 := Elkies28.K28R009.datum006.translatedRoot
  exponent := Elkies28.K28R009.datum004.exponent
  root0 := Elkies28.K28R009.datum004.root
  root1 := Elkies28.K28R009.datum005.root
  root2 := Elkies28.K28R009.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1819, by decide⟩ ⟨1820, by decide⟩ ⟨1821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133948) = [(1819, 2), (1820, 2), (1821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum004 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum005 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum006 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum004 (mem009 Elkies28.K28R009.datum004 hm0) ⟨1819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum005 (mem009 Elkies28.K28R009.datum005 hm1) ⟨1820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum006 (mem009 Elkies28.K28R009.datum006 hm2) ⟨1821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133948

namespace Row133949
local instance : Fact (Nat.Prime 15731) := ⟨Elkies28.K28R009.datum007.prime⟩
noncomputable def split : SplitData 15731 where
  t0 := Elkies28.K28R009.datum007.translatedRoot
  t1 := Elkies28.K28R009.datum008.translatedRoot
  t2 := Elkies28.K28R009.datum009.translatedRoot
  exponent := Elkies28.K28R009.datum007.exponent
  root0 := Elkies28.K28R009.datum007.root
  root1 := Elkies28.K28R009.datum008.root
  root2 := Elkies28.K28R009.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1822, by decide⟩ ⟨1823, by decide⟩ ⟨1824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133949) = [(1822, 2), (1823, 2), (1824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum007 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum008 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum009 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum007 (mem009 Elkies28.K28R009.datum007 hm0) ⟨1822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum008 (mem009 Elkies28.K28R009.datum008 hm1) ⟨1823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum009 (mem009 Elkies28.K28R009.datum009 hm2) ⟨1824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133949

namespace Row133950
local instance : Fact (Nat.Prime 15739) := ⟨Elkies28.K28R009.datum012.prime⟩
noncomputable def split : SplitData 15739 where
  t0 := Elkies28.K28R009.datum012.translatedRoot
  t1 := Elkies28.K28R009.datum013.translatedRoot
  t2 := Elkies28.K28R009.datum014.translatedRoot
  exponent := Elkies28.K28R009.datum012.exponent
  root0 := Elkies28.K28R009.datum012.root
  root1 := Elkies28.K28R009.datum013.root
  root2 := Elkies28.K28R009.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1827, by decide⟩ ⟨1828, by decide⟩ ⟨1829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133950) = [(1827, 2), (1828, 2), (1829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum012 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum013 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum014 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum012 (mem009 Elkies28.K28R009.datum012 hm0) ⟨1827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum013 (mem009 Elkies28.K28R009.datum013 hm1) ⟨1828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum014 (mem009 Elkies28.K28R009.datum014 hm2) ⟨1829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133950

namespace Row133951
local instance : Fact (Nat.Prime 15787) := ⟨Elkies28.K28R009.datum019.prime⟩
noncomputable def split : SplitData 15787 where
  t0 := Elkies28.K28R009.datum019.translatedRoot
  t1 := Elkies28.K28R009.datum020.translatedRoot
  t2 := Elkies28.K28R009.datum021.translatedRoot
  exponent := Elkies28.K28R009.datum019.exponent
  root0 := Elkies28.K28R009.datum019.root
  root1 := Elkies28.K28R009.datum020.root
  root2 := Elkies28.K28R009.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1834, by decide⟩ ⟨1835, by decide⟩ ⟨1836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133951) = [(1834, 2), (1835, 2), (1836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum019 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum020 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum021 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum019 (mem009 Elkies28.K28R009.datum019 hm0) ⟨1834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum020 (mem009 Elkies28.K28R009.datum020 hm1) ⟨1835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum021 (mem009 Elkies28.K28R009.datum021 hm2) ⟨1836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133951

namespace Row133952
local instance : Fact (Nat.Prime 15973) := ⟨Elkies28.K28R009.datum036.prime⟩
noncomputable def split : SplitData 15973 where
  t0 := Elkies28.K28R009.datum036.translatedRoot
  t1 := Elkies28.K28R009.datum037.translatedRoot
  t2 := Elkies28.K28R009.datum038.translatedRoot
  exponent := Elkies28.K28R009.datum036.exponent
  root0 := Elkies28.K28R009.datum036.root
  root1 := Elkies28.K28R009.datum037.root
  root2 := Elkies28.K28R009.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1851, by decide⟩ ⟨1852, by decide⟩ ⟨1853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133952) = [(1851, 2), (1852, 2), (1853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum036 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum037 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum038 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum036 (mem009 Elkies28.K28R009.datum036 hm0) ⟨1851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum037 (mem009 Elkies28.K28R009.datum037 hm1) ⟨1852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum038 (mem009 Elkies28.K28R009.datum038 hm2) ⟨1853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133952

namespace Row133953
local instance : Fact (Nat.Prime 15991) := ⟨Elkies28.K28R009.datum039.prime⟩
noncomputable def split : SplitData 15991 where
  t0 := Elkies28.K28R009.datum039.translatedRoot
  t1 := Elkies28.K28R009.datum040.translatedRoot
  t2 := Elkies28.K28R009.datum041.translatedRoot
  exponent := Elkies28.K28R009.datum039.exponent
  root0 := Elkies28.K28R009.datum039.root
  root1 := Elkies28.K28R009.datum040.root
  root2 := Elkies28.K28R009.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1854, by decide⟩ ⟨1855, by decide⟩ ⟨1856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133953) = [(1854, 2), (1855, 2), (1856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum039 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum040 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum041 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum039 (mem009 Elkies28.K28R009.datum039 hm0) ⟨1854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum040 (mem009 Elkies28.K28R009.datum040 hm1) ⟨1855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum041 (mem009 Elkies28.K28R009.datum041 hm2) ⟨1856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133953

namespace Row133954
local instance : Fact (Nat.Prime 16067) := ⟨Elkies28.K28R009.datum044.prime⟩
noncomputable def split : SplitData 16067 where
  t0 := Elkies28.K28R009.datum044.translatedRoot
  t1 := Elkies28.K28R009.datum045.translatedRoot
  t2 := Elkies28.K28R009.datum046.translatedRoot
  exponent := Elkies28.K28R009.datum044.exponent
  root0 := Elkies28.K28R009.datum044.root
  root1 := Elkies28.K28R009.datum045.root
  root2 := Elkies28.K28R009.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1859, by decide⟩ ⟨1860, by decide⟩ ⟨1861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133954) = [(1859, 2), (1860, 2), (1861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum044 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum045 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum046 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum044 (mem009 Elkies28.K28R009.datum044 hm0) ⟨1859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum045 (mem009 Elkies28.K28R009.datum045 hm1) ⟨1860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum046 (mem009 Elkies28.K28R009.datum046 hm2) ⟨1861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133954

namespace Row133955
local instance : Fact (Nat.Prime 16127) := ⟨Elkies28.K28R009.datum049.prime⟩
noncomputable def split : SplitData 16127 where
  t0 := Elkies28.K28R009.datum049.translatedRoot
  t1 := Elkies28.K28R009.datum050.translatedRoot
  t2 := Elkies28.K28R009.datum051.translatedRoot
  exponent := Elkies28.K28R009.datum049.exponent
  root0 := Elkies28.K28R009.datum049.root
  root1 := Elkies28.K28R009.datum050.root
  root2 := Elkies28.K28R009.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1864, by decide⟩ ⟨1865, by decide⟩ ⟨1866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133955) = [(1864, 2), (1865, 2), (1866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum049 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum050 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum051 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum049 (mem009 Elkies28.K28R009.datum049 hm0) ⟨1864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum050 (mem009 Elkies28.K28R009.datum050 hm1) ⟨1865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum051 (mem009 Elkies28.K28R009.datum051 hm2) ⟨1866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133955

namespace Row133956
local instance : Fact (Nat.Prime 16223) := ⟨Elkies28.K28R009.datum058.prime⟩
noncomputable def split : SplitData 16223 where
  t0 := Elkies28.K28R009.datum058.translatedRoot
  t1 := Elkies28.K28R009.datum059.translatedRoot
  t2 := Elkies28.K28R009.datum060.translatedRoot
  exponent := Elkies28.K28R009.datum058.exponent
  root0 := Elkies28.K28R009.datum058.root
  root1 := Elkies28.K28R009.datum059.root
  root2 := Elkies28.K28R009.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1873, by decide⟩ ⟨1874, by decide⟩ ⟨1875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133956) = [(1873, 2), (1874, 2), (1875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum058 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum059 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum060 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum058 (mem009 Elkies28.K28R009.datum058 hm0) ⟨1873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum059 (mem009 Elkies28.K28R009.datum059 hm1) ⟨1874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum060 (mem009 Elkies28.K28R009.datum060 hm2) ⟨1875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133956

namespace Row133957
local instance : Fact (Nat.Prime 16267) := ⟨Elkies28.K28R009.datum063.prime⟩
noncomputable def split : SplitData 16267 where
  t0 := Elkies28.K28R009.datum063.translatedRoot
  t1 := Elkies28.K28R009.datum064.translatedRoot
  t2 := Elkies28.K28R009.datum065.translatedRoot
  exponent := Elkies28.K28R009.datum063.exponent
  root0 := Elkies28.K28R009.datum063.root
  root1 := Elkies28.K28R009.datum064.root
  root2 := Elkies28.K28R009.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1878, by decide⟩ ⟨1879, by decide⟩ ⟨1880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133957) = [(1878, 2), (1879, 2), (1880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum063 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum064 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum065 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum063 (mem009 Elkies28.K28R009.datum063 hm0) ⟨1878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum064 (mem009 Elkies28.K28R009.datum064 hm1) ⟨1879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum065 (mem009 Elkies28.K28R009.datum065 hm2) ⟨1880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133957

namespace Row133958
local instance : Fact (Nat.Prime 16339) := ⟨Elkies28.K28R009.datum067.prime⟩
noncomputable def split : SplitData 16339 where
  t0 := Elkies28.K28R009.datum067.translatedRoot
  t1 := Elkies28.K28R009.datum068.translatedRoot
  t2 := Elkies28.K28R009.datum069.translatedRoot
  exponent := Elkies28.K28R009.datum067.exponent
  root0 := Elkies28.K28R009.datum067.root
  root1 := Elkies28.K28R009.datum068.root
  root2 := Elkies28.K28R009.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1882, by decide⟩ ⟨1883, by decide⟩ ⟨1884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133958) = [(1882, 2), (1883, 2), (1884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum067 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum068 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum069 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum067 (mem009 Elkies28.K28R009.datum067 hm0) ⟨1882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum068 (mem009 Elkies28.K28R009.datum068 hm1) ⟨1883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum069 (mem009 Elkies28.K28R009.datum069 hm2) ⟨1884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133958

namespace Row133959
local instance : Fact (Nat.Prime 16381) := ⟨Elkies28.K28R009.datum074.prime⟩
noncomputable def split : SplitData 16381 where
  t0 := Elkies28.K28R009.datum074.translatedRoot
  t1 := Elkies28.K28R009.datum075.translatedRoot
  t2 := Elkies28.K28R009.datum076.translatedRoot
  exponent := Elkies28.K28R009.datum074.exponent
  root0 := Elkies28.K28R009.datum074.root
  root1 := Elkies28.K28R009.datum075.root
  root2 := Elkies28.K28R009.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1889, by decide⟩ ⟨1890, by decide⟩ ⟨1891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133959) = [(1889, 2), (1890, 2), (1891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum074 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum075 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum076 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum074 (mem009 Elkies28.K28R009.datum074 hm0) ⟨1889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum075 (mem009 Elkies28.K28R009.datum075 hm1) ⟨1890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum076 (mem009 Elkies28.K28R009.datum076 hm2) ⟨1891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133959

namespace Row133960
local instance : Fact (Nat.Prime 16433) := ⟨Elkies28.K28R009.datum080.prime⟩
noncomputable def split : SplitData 16433 where
  t0 := Elkies28.K28R009.datum080.translatedRoot
  t1 := Elkies28.K28R009.datum081.translatedRoot
  t2 := Elkies28.K28R009.datum082.translatedRoot
  exponent := Elkies28.K28R009.datum080.exponent
  root0 := Elkies28.K28R009.datum080.root
  root1 := Elkies28.K28R009.datum081.root
  root2 := Elkies28.K28R009.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1895, by decide⟩ ⟨1896, by decide⟩ ⟨1897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133960) = [(1895, 2), (1896, 2), (1897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum080 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum081 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum082 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum080 (mem009 Elkies28.K28R009.datum080 hm0) ⟨1895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum081 (mem009 Elkies28.K28R009.datum081 hm1) ⟨1896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum082 (mem009 Elkies28.K28R009.datum082 hm2) ⟨1897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133960

namespace Row133961
local instance : Fact (Nat.Prime 16477) := ⟨Elkies28.K28R009.datum086.prime⟩
noncomputable def split : SplitData 16477 where
  t0 := Elkies28.K28R009.datum086.translatedRoot
  t1 := Elkies28.K28R009.datum087.translatedRoot
  t2 := Elkies28.K28R009.datum088.translatedRoot
  exponent := Elkies28.K28R009.datum086.exponent
  root0 := Elkies28.K28R009.datum086.root
  root1 := Elkies28.K28R009.datum087.root
  root2 := Elkies28.K28R009.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1901, by decide⟩ ⟨1902, by decide⟩ ⟨1903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133961) = [(1901, 2), (1902, 2), (1903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum086 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum087 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum088 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum086 (mem009 Elkies28.K28R009.datum086 hm0) ⟨1901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum087 (mem009 Elkies28.K28R009.datum087 hm1) ⟨1902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum088 (mem009 Elkies28.K28R009.datum088 hm2) ⟨1903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133961

namespace Row133962
local instance : Fact (Nat.Prime 16553) := ⟨Elkies28.K28R009.datum094.prime⟩
noncomputable def split : SplitData 16553 where
  t0 := Elkies28.K28R009.datum094.translatedRoot
  t1 := Elkies28.K28R009.datum095.translatedRoot
  t2 := Elkies28.K28R009.datum096.translatedRoot
  exponent := Elkies28.K28R009.datum094.exponent
  root0 := Elkies28.K28R009.datum094.root
  root1 := Elkies28.K28R009.datum095.root
  root2 := Elkies28.K28R009.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1909, by decide⟩ ⟨1910, by decide⟩ ⟨1911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133962) = [(1909, 2), (1910, 2), (1911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum094 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum095 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum096 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum094 (mem009 Elkies28.K28R009.datum094 hm0) ⟨1909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum095 (mem009 Elkies28.K28R009.datum095 hm1) ⟨1910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum096 (mem009 Elkies28.K28R009.datum096 hm2) ⟨1911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133962

namespace Row133963
local instance : Fact (Nat.Prime 16607) := ⟨Elkies28.K28R009.datum101.prime⟩
noncomputable def split : SplitData 16607 where
  t0 := Elkies28.K28R009.datum101.translatedRoot
  t1 := Elkies28.K28R009.datum102.translatedRoot
  t2 := Elkies28.K28R009.datum103.translatedRoot
  exponent := Elkies28.K28R009.datum101.exponent
  root0 := Elkies28.K28R009.datum101.root
  root1 := Elkies28.K28R009.datum102.root
  root2 := Elkies28.K28R009.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1916, by decide⟩ ⟨1917, by decide⟩ ⟨1918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133963) = [(1916, 2), (1917, 2), (1918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum101 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum103 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum101 (mem009 Elkies28.K28R009.datum101 hm0) ⟨1916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum102 (mem009 Elkies28.K28R009.datum102 hm1) ⟨1917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum103 (mem009 Elkies28.K28R009.datum103 hm2) ⟨1918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133963

namespace Row133964
local instance : Fact (Nat.Prime 16673) := ⟨Elkies28.K28R009.datum110.prime⟩
noncomputable def split : SplitData 16673 where
  t0 := Elkies28.K28R009.datum110.translatedRoot
  t1 := Elkies28.K28R009.datum111.translatedRoot
  t2 := Elkies28.K28R009.datum112.translatedRoot
  exponent := Elkies28.K28R009.datum110.exponent
  root0 := Elkies28.K28R009.datum110.root
  root1 := Elkies28.K28R009.datum111.root
  root2 := Elkies28.K28R009.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1925, by decide⟩ ⟨1926, by decide⟩ ⟨1927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133964) = [(1925, 2), (1926, 2), (1927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum110 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum111 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum112 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum110 (mem009 Elkies28.K28R009.datum110 hm0) ⟨1925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum111 (mem009 Elkies28.K28R009.datum111 hm1) ⟨1926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum112 (mem009 Elkies28.K28R009.datum112 hm2) ⟨1927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133964

namespace Row133965
local instance : Fact (Nat.Prime 16693) := ⟨Elkies28.K28R009.datum113.prime⟩
noncomputable def split : SplitData 16693 where
  t0 := Elkies28.K28R009.datum113.translatedRoot
  t1 := Elkies28.K28R009.datum114.translatedRoot
  t2 := Elkies28.K28R009.datum115.translatedRoot
  exponent := Elkies28.K28R009.datum113.exponent
  root0 := Elkies28.K28R009.datum113.root
  root1 := Elkies28.K28R009.datum114.root
  root2 := Elkies28.K28R009.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1928, by decide⟩ ⟨1929, by decide⟩ ⟨1930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133965) = [(1928, 2), (1929, 2), (1930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum113 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum114 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum115 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum113 (mem009 Elkies28.K28R009.datum113 hm0) ⟨1928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum114 (mem009 Elkies28.K28R009.datum114 hm1) ⟨1929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum115 (mem009 Elkies28.K28R009.datum115 hm2) ⟨1930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133965

namespace Row133966
local instance : Fact (Nat.Prime 16699) := ⟨Elkies28.K28R009.datum116.prime⟩
noncomputable def split : SplitData 16699 where
  t0 := Elkies28.K28R009.datum116.translatedRoot
  t1 := Elkies28.K28R009.datum117.translatedRoot
  t2 := Elkies28.K28R009.datum118.translatedRoot
  exponent := Elkies28.K28R009.datum116.exponent
  root0 := Elkies28.K28R009.datum116.root
  root1 := Elkies28.K28R009.datum117.root
  root2 := Elkies28.K28R009.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1931, by decide⟩ ⟨1932, by decide⟩ ⟨1933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133966) = [(1931, 2), (1932, 2), (1933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum116 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum117 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum118 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum116 (mem009 Elkies28.K28R009.datum116 hm0) ⟨1931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum117 (mem009 Elkies28.K28R009.datum117 hm1) ⟨1932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum118 (mem009 Elkies28.K28R009.datum118 hm2) ⟨1933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133966

namespace Row133967
local instance : Fact (Nat.Prime 16811) := ⟨Elkies28.K28R009.datum124.prime⟩
noncomputable def split : SplitData 16811 where
  t0 := Elkies28.K28R009.datum124.translatedRoot
  t1 := Elkies28.K28R009.datum125.translatedRoot
  t2 := Elkies28.K28R009.datum126.translatedRoot
  exponent := Elkies28.K28R009.datum124.exponent
  root0 := Elkies28.K28R009.datum124.root
  root1 := Elkies28.K28R009.datum125.root
  root2 := Elkies28.K28R009.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1939, by decide⟩ ⟨1940, by decide⟩ ⟨1941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133967) = [(1939, 2), (1940, 2), (1941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum124 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum125 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum126 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum124 (mem009 Elkies28.K28R009.datum124 hm0) ⟨1939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum125 (mem009 Elkies28.K28R009.datum125 hm1) ⟨1940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum126 (mem009 Elkies28.K28R009.datum126 hm2) ⟨1941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133967

namespace Row133968
local instance : Fact (Nat.Prime 16931) := ⟨Elkies28.K28R009.datum132.prime⟩
noncomputable def split : SplitData 16931 where
  t0 := Elkies28.K28R009.datum132.translatedRoot
  t1 := Elkies28.K28R009.datum133.translatedRoot
  t2 := Elkies28.K28R009.datum134.translatedRoot
  exponent := Elkies28.K28R009.datum132.exponent
  root0 := Elkies28.K28R009.datum132.root
  root1 := Elkies28.K28R009.datum133.root
  root2 := Elkies28.K28R009.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1947, by decide⟩ ⟨1948, by decide⟩ ⟨1949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133968) = [(1947, 2), (1948, 2), (1949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum132 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum133 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum134 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum132 (mem009 Elkies28.K28R009.datum132 hm0) ⟨1947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum133 (mem009 Elkies28.K28R009.datum133 hm1) ⟨1948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum134 (mem009 Elkies28.K28R009.datum134 hm2) ⟨1949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133968

namespace Row133969
local instance : Fact (Nat.Prime 16979) := ⟨Elkies28.K28R009.datum137.prime⟩
noncomputable def split : SplitData 16979 where
  t0 := Elkies28.K28R009.datum137.translatedRoot
  t1 := Elkies28.K28R009.datum138.translatedRoot
  t2 := Elkies28.K28R009.datum139.translatedRoot
  exponent := Elkies28.K28R009.datum137.exponent
  root0 := Elkies28.K28R009.datum137.root
  root1 := Elkies28.K28R009.datum138.root
  root2 := Elkies28.K28R009.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1952, by decide⟩ ⟨1953, by decide⟩ ⟨1954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133969) = [(1952, 2), (1953, 2), (1954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum137 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum138 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum139 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum137 (mem009 Elkies28.K28R009.datum137 hm0) ⟨1952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum138 (mem009 Elkies28.K28R009.datum138 hm1) ⟨1953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum139 (mem009 Elkies28.K28R009.datum139 hm2) ⟨1954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133969

namespace Row133970
local instance : Fact (Nat.Prime 16993) := ⟨Elkies28.K28R009.datum142.prime⟩
noncomputable def split : SplitData 16993 where
  t0 := Elkies28.K28R009.datum142.translatedRoot
  t1 := Elkies28.K28R009.datum143.translatedRoot
  t2 := Elkies28.K28R009.datum144.translatedRoot
  exponent := Elkies28.K28R009.datum142.exponent
  root0 := Elkies28.K28R009.datum142.root
  root1 := Elkies28.K28R009.datum143.root
  root2 := Elkies28.K28R009.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1957, by decide⟩ ⟨1958, by decide⟩ ⟨1959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133970) = [(1957, 2), (1958, 2), (1959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum142 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum143 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum144 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum142 (mem009 Elkies28.K28R009.datum142 hm0) ⟨1957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum143 (mem009 Elkies28.K28R009.datum143 hm1) ⟨1958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum144 (mem009 Elkies28.K28R009.datum144 hm2) ⟨1959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133970

namespace Row133971
local instance : Fact (Nat.Prime 17029) := ⟨Elkies28.K28R009.datum147.prime⟩
noncomputable def split : SplitData 17029 where
  t0 := Elkies28.K28R009.datum147.translatedRoot
  t1 := Elkies28.K28R009.datum148.translatedRoot
  t2 := Elkies28.K28R009.datum149.translatedRoot
  exponent := Elkies28.K28R009.datum147.exponent
  root0 := Elkies28.K28R009.datum147.root
  root1 := Elkies28.K28R009.datum148.root
  root2 := Elkies28.K28R009.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1962, by decide⟩ ⟨1963, by decide⟩ ⟨1964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133971) = [(1962, 2), (1963, 2), (1964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum147 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum148 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum149 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum147 (mem009 Elkies28.K28R009.datum147 hm0) ⟨1962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum148 (mem009 Elkies28.K28R009.datum148 hm1) ⟨1963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum149 (mem009 Elkies28.K28R009.datum149 hm2) ⟨1964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133971

namespace Row133972
local instance : Fact (Nat.Prime 17077) := ⟨Elkies28.K28R009.datum153.prime⟩
noncomputable def split : SplitData 17077 where
  t0 := Elkies28.K28R009.datum153.translatedRoot
  t1 := Elkies28.K28R009.datum154.translatedRoot
  t2 := Elkies28.K28R009.datum155.translatedRoot
  exponent := Elkies28.K28R009.datum153.exponent
  root0 := Elkies28.K28R009.datum153.root
  root1 := Elkies28.K28R009.datum154.root
  root2 := Elkies28.K28R009.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1968, by decide⟩ ⟨1969, by decide⟩ ⟨1970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133972) = [(1968, 2), (1969, 2), (1970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum153 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum154 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum155 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum153 (mem009 Elkies28.K28R009.datum153 hm0) ⟨1968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum154 (mem009 Elkies28.K28R009.datum154 hm1) ⟨1969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum155 (mem009 Elkies28.K28R009.datum155 hm2) ⟨1970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133972

namespace Row133973
local instance : Fact (Nat.Prime 17183) := ⟨Elkies28.K28R009.datum162.prime⟩
noncomputable def split : SplitData 17183 where
  t0 := Elkies28.K28R009.datum162.translatedRoot
  t1 := Elkies28.K28R009.datum163.translatedRoot
  t2 := Elkies28.K28R009.datum164.translatedRoot
  exponent := Elkies28.K28R009.datum162.exponent
  root0 := Elkies28.K28R009.datum162.root
  root1 := Elkies28.K28R009.datum163.root
  root2 := Elkies28.K28R009.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1977, by decide⟩ ⟨1978, by decide⟩ ⟨1979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133973) = [(1977, 2), (1978, 2), (1979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum162 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum163 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum164 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum162 (mem009 Elkies28.K28R009.datum162 hm0) ⟨1977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum163 (mem009 Elkies28.K28R009.datum163 hm1) ⟨1978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum164 (mem009 Elkies28.K28R009.datum164 hm2) ⟨1979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133973

namespace Row133974
local instance : Fact (Nat.Prime 17231) := ⟨Elkies28.K28R009.datum168.prime⟩
noncomputable def split : SplitData 17231 where
  t0 := Elkies28.K28R009.datum168.translatedRoot
  t1 := Elkies28.K28R009.datum169.translatedRoot
  t2 := Elkies28.K28R009.datum170.translatedRoot
  exponent := Elkies28.K28R009.datum168.exponent
  root0 := Elkies28.K28R009.datum168.root
  root1 := Elkies28.K28R009.datum169.root
  root2 := Elkies28.K28R009.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1983, by decide⟩ ⟨1984, by decide⟩ ⟨1985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133974) = [(1983, 2), (1984, 2), (1985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum168 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum169 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum170 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum168 (mem009 Elkies28.K28R009.datum168 hm0) ⟨1983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum169 (mem009 Elkies28.K28R009.datum169 hm1) ⟨1984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum170 (mem009 Elkies28.K28R009.datum170 hm2) ⟨1985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133974

namespace Row133975
local instance : Fact (Nat.Prime 17333) := ⟨Elkies28.K28R009.datum176.prime⟩
noncomputable def split : SplitData 17333 where
  t0 := Elkies28.K28R009.datum176.translatedRoot
  t1 := Elkies28.K28R009.datum177.translatedRoot
  t2 := Elkies28.K28R009.datum178.translatedRoot
  exponent := Elkies28.K28R009.datum176.exponent
  root0 := Elkies28.K28R009.datum176.root
  root1 := Elkies28.K28R009.datum177.root
  root2 := Elkies28.K28R009.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1991, by decide⟩ ⟨1992, by decide⟩ ⟨1993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133975) = [(1991, 2), (1992, 2), (1993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum176 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum177 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum178 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum176 (mem009 Elkies28.K28R009.datum176 hm0) ⟨1991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum177 (mem009 Elkies28.K28R009.datum177 hm1) ⟨1992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum178 (mem009 Elkies28.K28R009.datum178 hm2) ⟨1993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133975

namespace Row133976
local instance : Fact (Nat.Prime 17387) := ⟨Elkies28.K28R009.datum182.prime⟩
noncomputable def split : SplitData 17387 where
  t0 := Elkies28.K28R009.datum182.translatedRoot
  t1 := Elkies28.K28R009.datum183.translatedRoot
  t2 := Elkies28.K28R009.datum184.translatedRoot
  exponent := Elkies28.K28R009.datum182.exponent
  root0 := Elkies28.K28R009.datum182.root
  root1 := Elkies28.K28R009.datum183.root
  root2 := Elkies28.K28R009.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨1997, by decide⟩ ⟨1998, by decide⟩ ⟨1999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133976) = [(1997, 2), (1998, 2), (1999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum182 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum183 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum184 ∈ Elkies28.K28C009.rawData := by simp [Elkies28.K28C009.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum182 (mem009 Elkies28.K28R009.datum182 hm0) ⟨1997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum183 (mem009 Elkies28.K28R009.datum183 hm1) ⟨1998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum184 (mem009 Elkies28.K28R009.datum184 hm2) ⟨1999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133976

namespace Row133977
local instance : Fact (Nat.Prime 17443) := ⟨Elkies28.K28R009.datum189.prime⟩
noncomputable def split : SplitData 17443 where
  t0 := Elkies28.K28R009.datum189.translatedRoot
  t1 := Elkies28.K28R009.datum190.translatedRoot
  t2 := Elkies28.K28R009.datum191.translatedRoot
  exponent := Elkies28.K28R009.datum189.exponent
  root0 := Elkies28.K28R009.datum189.root
  root1 := Elkies28.K28R009.datum190.root
  root2 := Elkies28.K28R009.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2004, by decide⟩ ⟨2005, by decide⟩ ⟨2006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133977) = [(2004, 2), (2005, 2), (2006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum189 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum190 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum191 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum189 (mem010 Elkies28.K28R009.datum189 hm0) ⟨2004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum190 (mem010 Elkies28.K28R009.datum190 hm1) ⟨2005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum191 (mem010 Elkies28.K28R009.datum191 hm2) ⟨2006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133977

namespace Row133978
local instance : Fact (Nat.Prime 17483) := ⟨Elkies28.K28R009.datum195.prime⟩
noncomputable def split : SplitData 17483 where
  t0 := Elkies28.K28R009.datum195.translatedRoot
  t1 := Elkies28.K28R009.datum196.translatedRoot
  t2 := Elkies28.K28R009.datum197.translatedRoot
  exponent := Elkies28.K28R009.datum195.exponent
  root0 := Elkies28.K28R009.datum195.root
  root1 := Elkies28.K28R009.datum196.root
  root2 := Elkies28.K28R009.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2010, by decide⟩ ⟨2011, by decide⟩ ⟨2012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133978) = [(2010, 2), (2011, 2), (2012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum195 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum196 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum197 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R009.datum195 (mem010 Elkies28.K28R009.datum195 hm0) ⟨2010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum196 (mem010 Elkies28.K28R009.datum196 hm1) ⟨2011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R009.datum197 (mem010 Elkies28.K28R009.datum197 hm2) ⟨2012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133978

namespace Row133979
local instance : Fact (Nat.Prime 17579) := ⟨Elkies28.K28R010.datum006.prime⟩
noncomputable def split : SplitData 17579 where
  t0 := Elkies28.K28R010.datum006.translatedRoot
  t1 := Elkies28.K28R010.datum007.translatedRoot
  t2 := Elkies28.K28R010.datum008.translatedRoot
  exponent := Elkies28.K28R010.datum006.exponent
  root0 := Elkies28.K28R010.datum006.root
  root1 := Elkies28.K28R010.datum007.root
  root2 := Elkies28.K28R010.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2021, by decide⟩ ⟨2022, by decide⟩ ⟨2023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133979) = [(2021, 2), (2022, 2), (2023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum006 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum007 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum008 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum006 (mem010 Elkies28.K28R010.datum006 hm0) ⟨2021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum007 (mem010 Elkies28.K28R010.datum007 hm1) ⟨2022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum008 (mem010 Elkies28.K28R010.datum008 hm2) ⟨2023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133979

namespace Row133980
local instance : Fact (Nat.Prime 17597) := ⟨Elkies28.K28R010.datum009.prime⟩
noncomputable def split : SplitData 17597 where
  t0 := Elkies28.K28R010.datum009.translatedRoot
  t1 := Elkies28.K28R010.datum010.translatedRoot
  t2 := Elkies28.K28R010.datum011.translatedRoot
  exponent := Elkies28.K28R010.datum009.exponent
  root0 := Elkies28.K28R010.datum009.root
  root1 := Elkies28.K28R010.datum010.root
  root2 := Elkies28.K28R010.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2024, by decide⟩ ⟨2025, by decide⟩ ⟨2026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133980) = [(2024, 2), (2025, 2), (2026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum009 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum010 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum011 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum009 (mem010 Elkies28.K28R010.datum009 hm0) ⟨2024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum010 (mem010 Elkies28.K28R010.datum010 hm1) ⟨2025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum011 (mem010 Elkies28.K28R010.datum011 hm2) ⟨2026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133980

namespace Row133981
local instance : Fact (Nat.Prime 17599) := ⟨Elkies28.K28R010.datum012.prime⟩
noncomputable def split : SplitData 17599 where
  t0 := Elkies28.K28R010.datum012.translatedRoot
  t1 := Elkies28.K28R010.datum013.translatedRoot
  t2 := Elkies28.K28R010.datum014.translatedRoot
  exponent := Elkies28.K28R010.datum012.exponent
  root0 := Elkies28.K28R010.datum012.root
  root1 := Elkies28.K28R010.datum013.root
  root2 := Elkies28.K28R010.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2027, by decide⟩ ⟨2028, by decide⟩ ⟨2029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133981) = [(2027, 2), (2028, 2), (2029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum012 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum013 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum014 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum012 (mem010 Elkies28.K28R010.datum012 hm0) ⟨2027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum013 (mem010 Elkies28.K28R010.datum013 hm1) ⟨2028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum014 (mem010 Elkies28.K28R010.datum014 hm2) ⟨2029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133981

namespace Row133982
local instance : Fact (Nat.Prime 17609) := ⟨Elkies28.K28R010.datum015.prime⟩
noncomputable def split : SplitData 17609 where
  t0 := Elkies28.K28R010.datum015.translatedRoot
  t1 := Elkies28.K28R010.datum016.translatedRoot
  t2 := Elkies28.K28R010.datum017.translatedRoot
  exponent := Elkies28.K28R010.datum015.exponent
  root0 := Elkies28.K28R010.datum015.root
  root1 := Elkies28.K28R010.datum016.root
  root2 := Elkies28.K28R010.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2030, by decide⟩ ⟨2031, by decide⟩ ⟨2032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133982) = [(2030, 2), (2031, 2), (2032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum015 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum016 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum017 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum015 (mem010 Elkies28.K28R010.datum015 hm0) ⟨2030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum016 (mem010 Elkies28.K28R010.datum016 hm1) ⟨2031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum017 (mem010 Elkies28.K28R010.datum017 hm2) ⟨2032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133982

namespace Row133983
local instance : Fact (Nat.Prime 17713) := ⟨Elkies28.K28R010.datum021.prime⟩
noncomputable def split : SplitData 17713 where
  t0 := Elkies28.K28R010.datum021.translatedRoot
  t1 := Elkies28.K28R010.datum022.translatedRoot
  t2 := Elkies28.K28R010.datum023.translatedRoot
  exponent := Elkies28.K28R010.datum021.exponent
  root0 := Elkies28.K28R010.datum021.root
  root1 := Elkies28.K28R010.datum022.root
  root2 := Elkies28.K28R010.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2036, by decide⟩ ⟨2037, by decide⟩ ⟨2038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133983) = [(2036, 2), (2037, 2), (2038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum021 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum022 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum023 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum021 (mem010 Elkies28.K28R010.datum021 hm0) ⟨2036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum022 (mem010 Elkies28.K28R010.datum022 hm1) ⟨2037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum023 (mem010 Elkies28.K28R010.datum023 hm2) ⟨2038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133983

namespace Row133984
local instance : Fact (Nat.Prime 17791) := ⟨Elkies28.K28R010.datum030.prime⟩
noncomputable def split : SplitData 17791 where
  t0 := Elkies28.K28R010.datum030.translatedRoot
  t1 := Elkies28.K28R010.datum031.translatedRoot
  t2 := Elkies28.K28R010.datum032.translatedRoot
  exponent := Elkies28.K28R010.datum030.exponent
  root0 := Elkies28.K28R010.datum030.root
  root1 := Elkies28.K28R010.datum031.root
  root2 := Elkies28.K28R010.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2045, by decide⟩ ⟨2046, by decide⟩ ⟨2047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133984) = [(2045, 2), (2046, 2), (2047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum030 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum031 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum032 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum030 (mem010 Elkies28.K28R010.datum030 hm0) ⟨2045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum031 (mem010 Elkies28.K28R010.datum031 hm1) ⟨2046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum032 (mem010 Elkies28.K28R010.datum032 hm2) ⟨2047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133984

namespace Row133985
local instance : Fact (Nat.Prime 17863) := ⟨Elkies28.K28R010.datum036.prime⟩
noncomputable def split : SplitData 17863 where
  t0 := Elkies28.K28R010.datum036.translatedRoot
  t1 := Elkies28.K28R010.datum037.translatedRoot
  t2 := Elkies28.K28R010.datum038.translatedRoot
  exponent := Elkies28.K28R010.datum036.exponent
  root0 := Elkies28.K28R010.datum036.root
  root1 := Elkies28.K28R010.datum037.root
  root2 := Elkies28.K28R010.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2051, by decide⟩ ⟨2052, by decide⟩ ⟨2053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133985) = [(2051, 2), (2052, 2), (2053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum036 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum037 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum038 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum036 (mem010 Elkies28.K28R010.datum036 hm0) ⟨2051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum037 (mem010 Elkies28.K28R010.datum037 hm1) ⟨2052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum038 (mem010 Elkies28.K28R010.datum038 hm2) ⟨2053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133985

namespace Row133986
local instance : Fact (Nat.Prime 17891) := ⟨Elkies28.K28R010.datum039.prime⟩
noncomputable def split : SplitData 17891 where
  t0 := Elkies28.K28R010.datum039.translatedRoot
  t1 := Elkies28.K28R010.datum040.translatedRoot
  t2 := Elkies28.K28R010.datum041.translatedRoot
  exponent := Elkies28.K28R010.datum039.exponent
  root0 := Elkies28.K28R010.datum039.root
  root1 := Elkies28.K28R010.datum040.root
  root2 := Elkies28.K28R010.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2054, by decide⟩ ⟨2055, by decide⟩ ⟨2056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133986) = [(2054, 2), (2055, 2), (2056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum039 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum040 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum041 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum039 (mem010 Elkies28.K28R010.datum039 hm0) ⟨2054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum040 (mem010 Elkies28.K28R010.datum040 hm1) ⟨2055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum041 (mem010 Elkies28.K28R010.datum041 hm2) ⟨2056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133986

namespace Row133987
local instance : Fact (Nat.Prime 17903) := ⟨Elkies28.K28R010.datum042.prime⟩
noncomputable def split : SplitData 17903 where
  t0 := Elkies28.K28R010.datum042.translatedRoot
  t1 := Elkies28.K28R010.datum043.translatedRoot
  t2 := Elkies28.K28R010.datum044.translatedRoot
  exponent := Elkies28.K28R010.datum042.exponent
  root0 := Elkies28.K28R010.datum042.root
  root1 := Elkies28.K28R010.datum043.root
  root2 := Elkies28.K28R010.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2057, by decide⟩ ⟨2058, by decide⟩ ⟨2059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133987) = [(2057, 2), (2058, 2), (2059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum042 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum043 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum044 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum042 (mem010 Elkies28.K28R010.datum042 hm0) ⟨2057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum043 (mem010 Elkies28.K28R010.datum043 hm1) ⟨2058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum044 (mem010 Elkies28.K28R010.datum044 hm2) ⟨2059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133987

namespace Row133988
local instance : Fact (Nat.Prime 17909) := ⟨Elkies28.K28R010.datum045.prime⟩
noncomputable def split : SplitData 17909 where
  t0 := Elkies28.K28R010.datum045.translatedRoot
  t1 := Elkies28.K28R010.datum046.translatedRoot
  t2 := Elkies28.K28R010.datum047.translatedRoot
  exponent := Elkies28.K28R010.datum045.exponent
  root0 := Elkies28.K28R010.datum045.root
  root1 := Elkies28.K28R010.datum046.root
  root2 := Elkies28.K28R010.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2060, by decide⟩ ⟨2061, by decide⟩ ⟨2062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133988) = [(2060, 2), (2061, 2), (2062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum045 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum046 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum047 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum045 (mem010 Elkies28.K28R010.datum045 hm0) ⟨2060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum046 (mem010 Elkies28.K28R010.datum046 hm1) ⟨2061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum047 (mem010 Elkies28.K28R010.datum047 hm2) ⟨2062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133988

namespace Row133989
local instance : Fact (Nat.Prime 17921) := ⟨Elkies28.K28R010.datum049.prime⟩
noncomputable def split : SplitData 17921 where
  t0 := Elkies28.K28R010.datum049.translatedRoot
  t1 := Elkies28.K28R010.datum050.translatedRoot
  t2 := Elkies28.K28R010.datum051.translatedRoot
  exponent := Elkies28.K28R010.datum049.exponent
  root0 := Elkies28.K28R010.datum049.root
  root1 := Elkies28.K28R010.datum050.root
  root2 := Elkies28.K28R010.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2064, by decide⟩ ⟨2065, by decide⟩ ⟨2066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133989) = [(2064, 2), (2065, 2), (2066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum049 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum050 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum051 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum049 (mem010 Elkies28.K28R010.datum049 hm0) ⟨2064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum050 (mem010 Elkies28.K28R010.datum050 hm1) ⟨2065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum051 (mem010 Elkies28.K28R010.datum051 hm2) ⟨2066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133989

namespace Row133990
local instance : Fact (Nat.Prime 17977) := ⟨Elkies28.K28R010.datum054.prime⟩
noncomputable def split : SplitData 17977 where
  t0 := Elkies28.K28R010.datum054.translatedRoot
  t1 := Elkies28.K28R010.datum055.translatedRoot
  t2 := Elkies28.K28R010.datum056.translatedRoot
  exponent := Elkies28.K28R010.datum054.exponent
  root0 := Elkies28.K28R010.datum054.root
  root1 := Elkies28.K28R010.datum055.root
  root2 := Elkies28.K28R010.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2069, by decide⟩ ⟨2070, by decide⟩ ⟨2071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133990) = [(2069, 2), (2070, 2), (2071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum054 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum055 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum056 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum054 (mem010 Elkies28.K28R010.datum054 hm0) ⟨2069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum055 (mem010 Elkies28.K28R010.datum055 hm1) ⟨2070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum056 (mem010 Elkies28.K28R010.datum056 hm2) ⟨2071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133990

namespace Row133991
local instance : Fact (Nat.Prime 18041) := ⟨Elkies28.K28R010.datum058.prime⟩
noncomputable def split : SplitData 18041 where
  t0 := Elkies28.K28R010.datum058.translatedRoot
  t1 := Elkies28.K28R010.datum059.translatedRoot
  t2 := Elkies28.K28R010.datum060.translatedRoot
  exponent := Elkies28.K28R010.datum058.exponent
  root0 := Elkies28.K28R010.datum058.root
  root1 := Elkies28.K28R010.datum059.root
  root2 := Elkies28.K28R010.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2073, by decide⟩ ⟨2074, by decide⟩ ⟨2075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133991) = [(2073, 2), (2074, 2), (2075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum058 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum059 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum060 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum058 (mem010 Elkies28.K28R010.datum058 hm0) ⟨2073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum059 (mem010 Elkies28.K28R010.datum059 hm1) ⟨2074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum060 (mem010 Elkies28.K28R010.datum060 hm2) ⟨2075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133991

namespace Row133992
local instance : Fact (Nat.Prime 18043) := ⟨Elkies28.K28R010.datum061.prime⟩
noncomputable def split : SplitData 18043 where
  t0 := Elkies28.K28R010.datum061.translatedRoot
  t1 := Elkies28.K28R010.datum062.translatedRoot
  t2 := Elkies28.K28R010.datum063.translatedRoot
  exponent := Elkies28.K28R010.datum061.exponent
  root0 := Elkies28.K28R010.datum061.root
  root1 := Elkies28.K28R010.datum062.root
  root2 := Elkies28.K28R010.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2076, by decide⟩ ⟨2077, by decide⟩ ⟨2078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133992) = [(2076, 2), (2077, 2), (2078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum061 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum062 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum063 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum061 (mem010 Elkies28.K28R010.datum061 hm0) ⟨2076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum062 (mem010 Elkies28.K28R010.datum062 hm1) ⟨2077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum063 (mem010 Elkies28.K28R010.datum063 hm2) ⟨2078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133992

namespace Row133993
local instance : Fact (Nat.Prime 18097) := ⟨Elkies28.K28R010.datum066.prime⟩
noncomputable def split : SplitData 18097 where
  t0 := Elkies28.K28R010.datum066.translatedRoot
  t1 := Elkies28.K28R010.datum067.translatedRoot
  t2 := Elkies28.K28R010.datum068.translatedRoot
  exponent := Elkies28.K28R010.datum066.exponent
  root0 := Elkies28.K28R010.datum066.root
  root1 := Elkies28.K28R010.datum067.root
  root2 := Elkies28.K28R010.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2081, by decide⟩ ⟨2082, by decide⟩ ⟨2083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133993) = [(2081, 2), (2082, 2), (2083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum066 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum067 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum068 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum066 (mem010 Elkies28.K28R010.datum066 hm0) ⟨2081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum067 (mem010 Elkies28.K28R010.datum067 hm1) ⟨2082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum068 (mem010 Elkies28.K28R010.datum068 hm2) ⟨2083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133993

namespace Row133994
local instance : Fact (Nat.Prime 18229) := ⟨Elkies28.K28R010.datum076.prime⟩
noncomputable def split : SplitData 18229 where
  t0 := Elkies28.K28R010.datum076.translatedRoot
  t1 := Elkies28.K28R010.datum077.translatedRoot
  t2 := Elkies28.K28R010.datum078.translatedRoot
  exponent := Elkies28.K28R010.datum076.exponent
  root0 := Elkies28.K28R010.datum076.root
  root1 := Elkies28.K28R010.datum077.root
  root2 := Elkies28.K28R010.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2091, by decide⟩ ⟨2092, by decide⟩ ⟨2093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133994) = [(2091, 2), (2092, 2), (2093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum076 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum077 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum078 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum076 (mem010 Elkies28.K28R010.datum076 hm0) ⟨2091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum077 (mem010 Elkies28.K28R010.datum077 hm1) ⟨2092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum078 (mem010 Elkies28.K28R010.datum078 hm2) ⟨2093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133994

namespace Row133995
local instance : Fact (Nat.Prime 18287) := ⟨Elkies28.K28R010.datum084.prime⟩
noncomputable def split : SplitData 18287 where
  t0 := Elkies28.K28R010.datum084.translatedRoot
  t1 := Elkies28.K28R010.datum085.translatedRoot
  t2 := Elkies28.K28R010.datum086.translatedRoot
  exponent := Elkies28.K28R010.datum084.exponent
  root0 := Elkies28.K28R010.datum084.root
  root1 := Elkies28.K28R010.datum085.root
  root2 := Elkies28.K28R010.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2099, by decide⟩ ⟨2100, by decide⟩ ⟨2101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133995) = [(2099, 2), (2100, 2), (2101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum084 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum085 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum086 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum084 (mem010 Elkies28.K28R010.datum084 hm0) ⟨2099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum085 (mem010 Elkies28.K28R010.datum085 hm1) ⟨2100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum086 (mem010 Elkies28.K28R010.datum086 hm2) ⟨2101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133995

namespace Row133996
local instance : Fact (Nat.Prime 18329) := ⟨Elkies28.K28R010.datum089.prime⟩
noncomputable def split : SplitData 18329 where
  t0 := Elkies28.K28R010.datum089.translatedRoot
  t1 := Elkies28.K28R010.datum090.translatedRoot
  t2 := Elkies28.K28R010.datum091.translatedRoot
  exponent := Elkies28.K28R010.datum089.exponent
  root0 := Elkies28.K28R010.datum089.root
  root1 := Elkies28.K28R010.datum090.root
  root2 := Elkies28.K28R010.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2104, by decide⟩ ⟨2105, by decide⟩ ⟨2106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133996) = [(2104, 2), (2105, 2), (2106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum089 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum090 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum091 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum089 (mem010 Elkies28.K28R010.datum089 hm0) ⟨2104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum090 (mem010 Elkies28.K28R010.datum090 hm1) ⟨2105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum091 (mem010 Elkies28.K28R010.datum091 hm2) ⟨2106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133996

namespace Row133997
local instance : Fact (Nat.Prime 18397) := ⟨Elkies28.K28R010.datum094.prime⟩
noncomputable def split : SplitData 18397 where
  t0 := Elkies28.K28R010.datum094.translatedRoot
  t1 := Elkies28.K28R010.datum095.translatedRoot
  t2 := Elkies28.K28R010.datum096.translatedRoot
  exponent := Elkies28.K28R010.datum094.exponent
  root0 := Elkies28.K28R010.datum094.root
  root1 := Elkies28.K28R010.datum095.root
  root2 := Elkies28.K28R010.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2109, by decide⟩ ⟨2110, by decide⟩ ⟨2111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133997) = [(2109, 2), (2110, 2), (2111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum094 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum095 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum096 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum094 (mem010 Elkies28.K28R010.datum094 hm0) ⟨2109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum095 (mem010 Elkies28.K28R010.datum095 hm1) ⟨2110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum096 (mem010 Elkies28.K28R010.datum096 hm2) ⟨2111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133997

namespace Row133998
local instance : Fact (Nat.Prime 18521) := ⟨Elkies28.K28R010.datum102.prime⟩
noncomputable def split : SplitData 18521 where
  t0 := Elkies28.K28R010.datum102.translatedRoot
  t1 := Elkies28.K28R010.datum103.translatedRoot
  t2 := Elkies28.K28R010.datum104.translatedRoot
  exponent := Elkies28.K28R010.datum102.exponent
  root0 := Elkies28.K28R010.datum102.root
  root1 := Elkies28.K28R010.datum103.root
  root2 := Elkies28.K28R010.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2117, by decide⟩ ⟨2118, by decide⟩ ⟨2119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133998) = [(2117, 2), (2118, 2), (2119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum102 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum103 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum104 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum102 (mem010 Elkies28.K28R010.datum102 hm0) ⟨2117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum103 (mem010 Elkies28.K28R010.datum103 hm1) ⟨2118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum104 (mem010 Elkies28.K28R010.datum104 hm2) ⟨2119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133998

namespace Row133999
local instance : Fact (Nat.Prime 18617) := ⟨Elkies28.K28R010.datum109.prime⟩
noncomputable def split : SplitData 18617 where
  t0 := Elkies28.K28R010.datum109.translatedRoot
  t1 := Elkies28.K28R010.datum110.translatedRoot
  t2 := Elkies28.K28R010.datum111.translatedRoot
  exponent := Elkies28.K28R010.datum109.exponent
  root0 := Elkies28.K28R010.datum109.root
  root1 := Elkies28.K28R010.datum110.root
  root2 := Elkies28.K28R010.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 133999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2124, by decide⟩ ⟨2125, by decide⟩ ⟨2126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 133999) = [(2124, 2), (2125, 2), (2126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum109 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum110 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum111 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum109 (mem010 Elkies28.K28R010.datum109 hm0) ⟨2124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum110 (mem010 Elkies28.K28R010.datum110 hm1) ⟨2125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum111 (mem010 Elkies28.K28R010.datum111 hm2) ⟨2126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row133999

namespace Row134000
local instance : Fact (Nat.Prime 18749) := ⟨Elkies28.K28R010.datum119.prime⟩
noncomputable def split : SplitData 18749 where
  t0 := Elkies28.K28R010.datum119.translatedRoot
  t1 := Elkies28.K28R010.datum120.translatedRoot
  t2 := Elkies28.K28R010.datum121.translatedRoot
  exponent := Elkies28.K28R010.datum119.exponent
  root0 := Elkies28.K28R010.datum119.root
  root1 := Elkies28.K28R010.datum120.root
  root2 := Elkies28.K28R010.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2134, by decide⟩ ⟨2135, by decide⟩ ⟨2136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134000) = [(2134, 2), (2135, 2), (2136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum119 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum120 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum121 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum119 (mem010 Elkies28.K28R010.datum119 hm0) ⟨2134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum120 (mem010 Elkies28.K28R010.datum120 hm1) ⟨2135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum121 (mem010 Elkies28.K28R010.datum121 hm2) ⟨2136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134000

namespace Row134001
local instance : Fact (Nat.Prime 18773) := ⟨Elkies28.K28R010.datum123.prime⟩
noncomputable def split : SplitData 18773 where
  t0 := Elkies28.K28R010.datum123.translatedRoot
  t1 := Elkies28.K28R010.datum124.translatedRoot
  t2 := Elkies28.K28R010.datum125.translatedRoot
  exponent := Elkies28.K28R010.datum123.exponent
  root0 := Elkies28.K28R010.datum123.root
  root1 := Elkies28.K28R010.datum124.root
  root2 := Elkies28.K28R010.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2138, by decide⟩ ⟨2139, by decide⟩ ⟨2140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134001) = [(2138, 2), (2139, 2), (2140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum123 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum124 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum125 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum123 (mem010 Elkies28.K28R010.datum123 hm0) ⟨2138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum124 (mem010 Elkies28.K28R010.datum124 hm1) ⟨2139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum125 (mem010 Elkies28.K28R010.datum125 hm2) ⟨2140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134001

namespace Row134002
local instance : Fact (Nat.Prime 18859) := ⟨Elkies28.K28R010.datum128.prime⟩
noncomputable def split : SplitData 18859 where
  t0 := Elkies28.K28R010.datum128.translatedRoot
  t1 := Elkies28.K28R010.datum129.translatedRoot
  t2 := Elkies28.K28R010.datum130.translatedRoot
  exponent := Elkies28.K28R010.datum128.exponent
  root0 := Elkies28.K28R010.datum128.root
  root1 := Elkies28.K28R010.datum129.root
  root2 := Elkies28.K28R010.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2143, by decide⟩ ⟨2144, by decide⟩ ⟨2145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134002) = [(2143, 2), (2144, 2), (2145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum128 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum129 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum130 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum128 (mem010 Elkies28.K28R010.datum128 hm0) ⟨2143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum129 (mem010 Elkies28.K28R010.datum129 hm1) ⟨2144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum130 (mem010 Elkies28.K28R010.datum130 hm2) ⟨2145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134002

namespace Row134003
local instance : Fact (Nat.Prime 18973) := ⟨Elkies28.K28R010.datum137.prime⟩
noncomputable def split : SplitData 18973 where
  t0 := Elkies28.K28R010.datum137.translatedRoot
  t1 := Elkies28.K28R010.datum138.translatedRoot
  t2 := Elkies28.K28R010.datum139.translatedRoot
  exponent := Elkies28.K28R010.datum137.exponent
  root0 := Elkies28.K28R010.datum137.root
  root1 := Elkies28.K28R010.datum138.root
  root2 := Elkies28.K28R010.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2152, by decide⟩ ⟨2153, by decide⟩ ⟨2154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134003) = [(2152, 2), (2153, 2), (2154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum137 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum138 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum139 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum137 (mem010 Elkies28.K28R010.datum137 hm0) ⟨2152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum138 (mem010 Elkies28.K28R010.datum138 hm1) ⟨2153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum139 (mem010 Elkies28.K28R010.datum139 hm2) ⟨2154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134003

namespace Row134004
local instance : Fact (Nat.Prime 19037) := ⟨Elkies28.K28R010.datum145.prime⟩
noncomputable def split : SplitData 19037 where
  t0 := Elkies28.K28R010.datum145.translatedRoot
  t1 := Elkies28.K28R010.datum146.translatedRoot
  t2 := Elkies28.K28R010.datum147.translatedRoot
  exponent := Elkies28.K28R010.datum145.exponent
  root0 := Elkies28.K28R010.datum145.root
  root1 := Elkies28.K28R010.datum146.root
  root2 := Elkies28.K28R010.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2160, by decide⟩ ⟨2161, by decide⟩ ⟨2162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134004) = [(2160, 2), (2161, 2), (2162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum145 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum146 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum147 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum145 (mem010 Elkies28.K28R010.datum145 hm0) ⟨2160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum146 (mem010 Elkies28.K28R010.datum146 hm1) ⟨2161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum147 (mem010 Elkies28.K28R010.datum147 hm2) ⟨2162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134004

namespace Row134005
local instance : Fact (Nat.Prime 19081) := ⟨Elkies28.K28R010.datum150.prime⟩
noncomputable def split : SplitData 19081 where
  t0 := Elkies28.K28R010.datum150.translatedRoot
  t1 := Elkies28.K28R010.datum151.translatedRoot
  t2 := Elkies28.K28R010.datum152.translatedRoot
  exponent := Elkies28.K28R010.datum150.exponent
  root0 := Elkies28.K28R010.datum150.root
  root1 := Elkies28.K28R010.datum151.root
  root2 := Elkies28.K28R010.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2165, by decide⟩ ⟨2166, by decide⟩ ⟨2167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134005) = [(2165, 2), (2166, 2), (2167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum150 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum151 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum152 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum150 (mem010 Elkies28.K28R010.datum150 hm0) ⟨2165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum151 (mem010 Elkies28.K28R010.datum151 hm1) ⟨2166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum152 (mem010 Elkies28.K28R010.datum152 hm2) ⟨2167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134005

namespace Row134006
local instance : Fact (Nat.Prime 19181) := ⟨Elkies28.K28R010.datum158.prime⟩
noncomputable def split : SplitData 19181 where
  t0 := Elkies28.K28R010.datum158.translatedRoot
  t1 := Elkies28.K28R010.datum159.translatedRoot
  t2 := Elkies28.K28R010.datum160.translatedRoot
  exponent := Elkies28.K28R010.datum158.exponent
  root0 := Elkies28.K28R010.datum158.root
  root1 := Elkies28.K28R010.datum159.root
  root2 := Elkies28.K28R010.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2173, by decide⟩ ⟨2174, by decide⟩ ⟨2175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134006) = [(2173, 2), (2174, 2), (2175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum158 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum159 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum160 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum158 (mem010 Elkies28.K28R010.datum158 hm0) ⟨2173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum159 (mem010 Elkies28.K28R010.datum159 hm1) ⟨2174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum160 (mem010 Elkies28.K28R010.datum160 hm2) ⟨2175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134006

namespace Row134007
local instance : Fact (Nat.Prime 19259) := ⟨Elkies28.K28R010.datum167.prime⟩
noncomputable def split : SplitData 19259 where
  t0 := Elkies28.K28R010.datum167.translatedRoot
  t1 := Elkies28.K28R010.datum168.translatedRoot
  t2 := Elkies28.K28R010.datum169.translatedRoot
  exponent := Elkies28.K28R010.datum167.exponent
  root0 := Elkies28.K28R010.datum167.root
  root1 := Elkies28.K28R010.datum168.root
  root2 := Elkies28.K28R010.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2182, by decide⟩ ⟨2183, by decide⟩ ⟨2184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134007) = [(2182, 2), (2183, 2), (2184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum167 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum168 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum169 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum167 (mem010 Elkies28.K28R010.datum167 hm0) ⟨2182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum168 (mem010 Elkies28.K28R010.datum168 hm1) ⟨2183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum169 (mem010 Elkies28.K28R010.datum169 hm2) ⟨2184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134007

namespace Row134008
local instance : Fact (Nat.Prime 19289) := ⟨Elkies28.K28R010.datum172.prime⟩
noncomputable def split : SplitData 19289 where
  t0 := Elkies28.K28R010.datum172.translatedRoot
  t1 := Elkies28.K28R010.datum173.translatedRoot
  t2 := Elkies28.K28R010.datum174.translatedRoot
  exponent := Elkies28.K28R010.datum172.exponent
  root0 := Elkies28.K28R010.datum172.root
  root1 := Elkies28.K28R010.datum173.root
  root2 := Elkies28.K28R010.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2187, by decide⟩ ⟨2188, by decide⟩ ⟨2189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134008) = [(2187, 2), (2188, 2), (2189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum172 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum173 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum174 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum172 (mem010 Elkies28.K28R010.datum172 hm0) ⟨2187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum173 (mem010 Elkies28.K28R010.datum173 hm1) ⟨2188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum174 (mem010 Elkies28.K28R010.datum174 hm2) ⟨2189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134008

namespace Row134009
local instance : Fact (Nat.Prime 19403) := ⟨Elkies28.K28R010.datum181.prime⟩
noncomputable def split : SplitData 19403 where
  t0 := Elkies28.K28R010.datum181.translatedRoot
  t1 := Elkies28.K28R010.datum182.translatedRoot
  t2 := Elkies28.K28R010.datum183.translatedRoot
  exponent := Elkies28.K28R010.datum181.exponent
  root0 := Elkies28.K28R010.datum181.root
  root1 := Elkies28.K28R010.datum182.root
  root2 := Elkies28.K28R010.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2196, by decide⟩ ⟨2197, by decide⟩ ⟨2198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134009) = [(2196, 2), (2197, 2), (2198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum181 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum182 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum183 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum181 (mem010 Elkies28.K28R010.datum181 hm0) ⟨2196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum182 (mem010 Elkies28.K28R010.datum182 hm1) ⟨2197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum183 (mem010 Elkies28.K28R010.datum183 hm2) ⟨2198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134009

namespace Row134010
local instance : Fact (Nat.Prime 19421) := ⟨Elkies28.K28R010.datum184.prime⟩
noncomputable def split : SplitData 19421 where
  t0 := Elkies28.K28R010.datum184.translatedRoot
  t1 := Elkies28.K28R010.datum185.translatedRoot
  t2 := Elkies28.K28R010.datum186.translatedRoot
  exponent := Elkies28.K28R010.datum184.exponent
  root0 := Elkies28.K28R010.datum184.root
  root1 := Elkies28.K28R010.datum185.root
  root2 := Elkies28.K28R010.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2199, by decide⟩ ⟨2200, by decide⟩ ⟨2201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134010) = [(2199, 2), (2200, 2), (2201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum184 ∈ Elkies28.K28C010.rawData := by simp [Elkies28.K28C010.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum185 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum186 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum184 (mem010 Elkies28.K28R010.datum184 hm0) ⟨2199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum185 (mem011 Elkies28.K28R010.datum185 hm1) ⟨2200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum186 (mem011 Elkies28.K28R010.datum186 hm2) ⟨2201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134010

namespace Row134011
local instance : Fact (Nat.Prime 19441) := ⟨Elkies28.K28R010.datum191.prime⟩
noncomputable def split : SplitData 19441 where
  t0 := Elkies28.K28R010.datum191.translatedRoot
  t1 := Elkies28.K28R010.datum192.translatedRoot
  t2 := Elkies28.K28R010.datum193.translatedRoot
  exponent := Elkies28.K28R010.datum191.exponent
  root0 := Elkies28.K28R010.datum191.root
  root1 := Elkies28.K28R010.datum192.root
  root2 := Elkies28.K28R010.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2206, by decide⟩ ⟨2207, by decide⟩ ⟨2208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134011) = [(2206, 2), (2207, 2), (2208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum191 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum192 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum193 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum191 (mem011 Elkies28.K28R010.datum191 hm0) ⟨2206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum192 (mem011 Elkies28.K28R010.datum192 hm1) ⟨2207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum193 (mem011 Elkies28.K28R010.datum193 hm2) ⟨2208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134011

namespace Row134012
local instance : Fact (Nat.Prime 19477) := ⟨Elkies28.K28R010.datum195.prime⟩
noncomputable def split : SplitData 19477 where
  t0 := Elkies28.K28R010.datum195.translatedRoot
  t1 := Elkies28.K28R010.datum196.translatedRoot
  t2 := Elkies28.K28R010.datum197.translatedRoot
  exponent := Elkies28.K28R010.datum195.exponent
  root0 := Elkies28.K28R010.datum195.root
  root1 := Elkies28.K28R010.datum196.root
  root2 := Elkies28.K28R010.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2210, by decide⟩ ⟨2211, by decide⟩ ⟨2212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134012) = [(2210, 2), (2211, 2), (2212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum195 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum196 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum197 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum195 (mem011 Elkies28.K28R010.datum195 hm0) ⟨2210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum196 (mem011 Elkies28.K28R010.datum196 hm1) ⟨2211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum197 (mem011 Elkies28.K28R010.datum197 hm2) ⟨2212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134012

namespace Row134013
local instance : Fact (Nat.Prime 19483) := ⟨Elkies28.K28R010.datum198.prime⟩
noncomputable def split : SplitData 19483 where
  t0 := Elkies28.K28R010.datum198.translatedRoot
  t1 := Elkies28.K28R010.datum199.translatedRoot
  t2 := Elkies28.K28R011.datum000.translatedRoot
  exponent := Elkies28.K28R010.datum198.exponent
  root0 := Elkies28.K28R010.datum198.root
  root1 := Elkies28.K28R010.datum199.root
  root2 := Elkies28.K28R011.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2213, by decide⟩ ⟨2214, by decide⟩ ⟨2215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134013) = [(2213, 2), (2214, 2), (2215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum198 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum199 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum000 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R010.datum198 (mem011 Elkies28.K28R010.datum198 hm0) ⟨2213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R010.datum199 (mem011 Elkies28.K28R010.datum199 hm1) ⟨2214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum000 (mem011 Elkies28.K28R011.datum000 hm2) ⟨2215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134013

namespace Row134014
local instance : Fact (Nat.Prime 19507) := ⟨Elkies28.K28R011.datum003.prime⟩
noncomputable def split : SplitData 19507 where
  t0 := Elkies28.K28R011.datum003.translatedRoot
  t1 := Elkies28.K28R011.datum004.translatedRoot
  t2 := Elkies28.K28R011.datum005.translatedRoot
  exponent := Elkies28.K28R011.datum003.exponent
  root0 := Elkies28.K28R011.datum003.root
  root1 := Elkies28.K28R011.datum004.root
  root2 := Elkies28.K28R011.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2218, by decide⟩ ⟨2219, by decide⟩ ⟨2220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134014) = [(2218, 2), (2219, 2), (2220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum003 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum004 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum005 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum003 (mem011 Elkies28.K28R011.datum003 hm0) ⟨2218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum004 (mem011 Elkies28.K28R011.datum004 hm1) ⟨2219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum005 (mem011 Elkies28.K28R011.datum005 hm2) ⟨2220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134014

namespace Row134015
local instance : Fact (Nat.Prime 19531) := ⟨Elkies28.K28R011.datum006.prime⟩
noncomputable def split : SplitData 19531 where
  t0 := Elkies28.K28R011.datum006.translatedRoot
  t1 := Elkies28.K28R011.datum007.translatedRoot
  t2 := Elkies28.K28R011.datum008.translatedRoot
  exponent := Elkies28.K28R011.datum006.exponent
  root0 := Elkies28.K28R011.datum006.root
  root1 := Elkies28.K28R011.datum007.root
  root2 := Elkies28.K28R011.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2221, by decide⟩ ⟨2222, by decide⟩ ⟨2223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134015) = [(2221, 2), (2222, 2), (2223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum006 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum007 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum008 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum006 (mem011 Elkies28.K28R011.datum006 hm0) ⟨2221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum007 (mem011 Elkies28.K28R011.datum007 hm1) ⟨2222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum008 (mem011 Elkies28.K28R011.datum008 hm2) ⟨2223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134015

namespace Row134016
local instance : Fact (Nat.Prime 19577) := ⟨Elkies28.K28R011.datum013.prime⟩
noncomputable def split : SplitData 19577 where
  t0 := Elkies28.K28R011.datum013.translatedRoot
  t1 := Elkies28.K28R011.datum014.translatedRoot
  t2 := Elkies28.K28R011.datum015.translatedRoot
  exponent := Elkies28.K28R011.datum013.exponent
  root0 := Elkies28.K28R011.datum013.root
  root1 := Elkies28.K28R011.datum014.root
  root2 := Elkies28.K28R011.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2228, by decide⟩ ⟨2229, by decide⟩ ⟨2230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134016) = [(2228, 2), (2229, 2), (2230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum013 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum014 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum015 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum013 (mem011 Elkies28.K28R011.datum013 hm0) ⟨2228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum014 (mem011 Elkies28.K28R011.datum014 hm1) ⟨2229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum015 (mem011 Elkies28.K28R011.datum015 hm2) ⟨2230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134016

namespace Row134017
local instance : Fact (Nat.Prime 19597) := ⟨Elkies28.K28R011.datum017.prime⟩
noncomputable def split : SplitData 19597 where
  t0 := Elkies28.K28R011.datum017.translatedRoot
  t1 := Elkies28.K28R011.datum018.translatedRoot
  t2 := Elkies28.K28R011.datum019.translatedRoot
  exponent := Elkies28.K28R011.datum017.exponent
  root0 := Elkies28.K28R011.datum017.root
  root1 := Elkies28.K28R011.datum018.root
  root2 := Elkies28.K28R011.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2232, by decide⟩ ⟨2233, by decide⟩ ⟨2234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134017) = [(2232, 2), (2233, 2), (2234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum017 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum018 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum019 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum017 (mem011 Elkies28.K28R011.datum017 hm0) ⟨2232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum018 (mem011 Elkies28.K28R011.datum018 hm1) ⟨2233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum019 (mem011 Elkies28.K28R011.datum019 hm2) ⟨2234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134017

namespace Row134018
local instance : Fact (Nat.Prime 19661) := ⟨Elkies28.K28R011.datum021.prime⟩
noncomputable def split : SplitData 19661 where
  t0 := Elkies28.K28R011.datum021.translatedRoot
  t1 := Elkies28.K28R011.datum022.translatedRoot
  t2 := Elkies28.K28R011.datum023.translatedRoot
  exponent := Elkies28.K28R011.datum021.exponent
  root0 := Elkies28.K28R011.datum021.root
  root1 := Elkies28.K28R011.datum022.root
  root2 := Elkies28.K28R011.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2236, by decide⟩ ⟨2237, by decide⟩ ⟨2238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134018) = [(2236, 2), (2237, 2), (2238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum021 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum022 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum023 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum021 (mem011 Elkies28.K28R011.datum021 hm0) ⟨2236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum022 (mem011 Elkies28.K28R011.datum022 hm1) ⟨2237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum023 (mem011 Elkies28.K28R011.datum023 hm2) ⟨2238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134018

namespace Row134019
local instance : Fact (Nat.Prime 19717) := ⟨Elkies28.K28R011.datum025.prime⟩
noncomputable def split : SplitData 19717 where
  t0 := Elkies28.K28R011.datum025.translatedRoot
  t1 := Elkies28.K28R011.datum026.translatedRoot
  t2 := Elkies28.K28R011.datum027.translatedRoot
  exponent := Elkies28.K28R011.datum025.exponent
  root0 := Elkies28.K28R011.datum025.root
  root1 := Elkies28.K28R011.datum026.root
  root2 := Elkies28.K28R011.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2240, by decide⟩ ⟨2241, by decide⟩ ⟨2242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134019) = [(2240, 2), (2241, 2), (2242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum025 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum026 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum027 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum025 (mem011 Elkies28.K28R011.datum025 hm0) ⟨2240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum026 (mem011 Elkies28.K28R011.datum026 hm1) ⟨2241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum027 (mem011 Elkies28.K28R011.datum027 hm2) ⟨2242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134019

namespace Row134020
local instance : Fact (Nat.Prime 19727) := ⟨Elkies28.K28R011.datum028.prime⟩
noncomputable def split : SplitData 19727 where
  t0 := Elkies28.K28R011.datum028.translatedRoot
  t1 := Elkies28.K28R011.datum029.translatedRoot
  t2 := Elkies28.K28R011.datum030.translatedRoot
  exponent := Elkies28.K28R011.datum028.exponent
  root0 := Elkies28.K28R011.datum028.root
  root1 := Elkies28.K28R011.datum029.root
  root2 := Elkies28.K28R011.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2243, by decide⟩ ⟨2244, by decide⟩ ⟨2245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134020) = [(2243, 2), (2244, 2), (2245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum028 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum029 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum030 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum028 (mem011 Elkies28.K28R011.datum028 hm0) ⟨2243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum029 (mem011 Elkies28.K28R011.datum029 hm1) ⟨2244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum030 (mem011 Elkies28.K28R011.datum030 hm2) ⟨2245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134020

namespace Row134021
local instance : Fact (Nat.Prime 19777) := ⟨Elkies28.K28R011.datum036.prime⟩
noncomputable def split : SplitData 19777 where
  t0 := Elkies28.K28R011.datum036.translatedRoot
  t1 := Elkies28.K28R011.datum037.translatedRoot
  t2 := Elkies28.K28R011.datum038.translatedRoot
  exponent := Elkies28.K28R011.datum036.exponent
  root0 := Elkies28.K28R011.datum036.root
  root1 := Elkies28.K28R011.datum037.root
  root2 := Elkies28.K28R011.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2251, by decide⟩ ⟨2252, by decide⟩ ⟨2253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134021) = [(2251, 2), (2252, 2), (2253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum036 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum037 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum038 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum036 (mem011 Elkies28.K28R011.datum036 hm0) ⟨2251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum037 (mem011 Elkies28.K28R011.datum037 hm1) ⟨2252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum038 (mem011 Elkies28.K28R011.datum038 hm2) ⟨2253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134021

namespace Row134022
local instance : Fact (Nat.Prime 19891) := ⟨Elkies28.K28R011.datum045.prime⟩
noncomputable def split : SplitData 19891 where
  t0 := Elkies28.K28R011.datum045.translatedRoot
  t1 := Elkies28.K28R011.datum046.translatedRoot
  t2 := Elkies28.K28R011.datum047.translatedRoot
  exponent := Elkies28.K28R011.datum045.exponent
  root0 := Elkies28.K28R011.datum045.root
  root1 := Elkies28.K28R011.datum046.root
  root2 := Elkies28.K28R011.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2260, by decide⟩ ⟨2261, by decide⟩ ⟨2262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134022) = [(2260, 2), (2261, 2), (2262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum045 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum046 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum047 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum045 (mem011 Elkies28.K28R011.datum045 hm0) ⟨2260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum046 (mem011 Elkies28.K28R011.datum046 hm1) ⟨2261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum047 (mem011 Elkies28.K28R011.datum047 hm2) ⟨2262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134022

namespace Row134023
local instance : Fact (Nat.Prime 19961) := ⟨Elkies28.K28R011.datum053.prime⟩
noncomputable def split : SplitData 19961 where
  t0 := Elkies28.K28R011.datum053.translatedRoot
  t1 := Elkies28.K28R011.datum054.translatedRoot
  t2 := Elkies28.K28R011.datum055.translatedRoot
  exponent := Elkies28.K28R011.datum053.exponent
  root0 := Elkies28.K28R011.datum053.root
  root1 := Elkies28.K28R011.datum054.root
  root2 := Elkies28.K28R011.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2268, by decide⟩ ⟨2269, by decide⟩ ⟨2270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134023) = [(2268, 2), (2269, 2), (2270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum053 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum054 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum055 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum053 (mem011 Elkies28.K28R011.datum053 hm0) ⟨2268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum054 (mem011 Elkies28.K28R011.datum054 hm1) ⟨2269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum055 (mem011 Elkies28.K28R011.datum055 hm2) ⟨2270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134023

namespace Row134024
local instance : Fact (Nat.Prime 20071) := ⟨Elkies28.K28R011.datum066.prime⟩
noncomputable def split : SplitData 20071 where
  t0 := Elkies28.K28R011.datum066.translatedRoot
  t1 := Elkies28.K28R011.datum067.translatedRoot
  t2 := Elkies28.K28R011.datum068.translatedRoot
  exponent := Elkies28.K28R011.datum066.exponent
  root0 := Elkies28.K28R011.datum066.root
  root1 := Elkies28.K28R011.datum067.root
  root2 := Elkies28.K28R011.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2281, by decide⟩ ⟨2282, by decide⟩ ⟨2283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134024) = [(2281, 2), (2282, 2), (2283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum066 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum067 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum068 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum066 (mem011 Elkies28.K28R011.datum066 hm0) ⟨2281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum067 (mem011 Elkies28.K28R011.datum067 hm1) ⟨2282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum068 (mem011 Elkies28.K28R011.datum068 hm2) ⟨2283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134024

namespace Row134025
local instance : Fact (Nat.Prime 20101) := ⟨Elkies28.K28R011.datum070.prime⟩
noncomputable def split : SplitData 20101 where
  t0 := Elkies28.K28R011.datum070.translatedRoot
  t1 := Elkies28.K28R011.datum071.translatedRoot
  t2 := Elkies28.K28R011.datum072.translatedRoot
  exponent := Elkies28.K28R011.datum070.exponent
  root0 := Elkies28.K28R011.datum070.root
  root1 := Elkies28.K28R011.datum071.root
  root2 := Elkies28.K28R011.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2285, by decide⟩ ⟨2286, by decide⟩ ⟨2287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134025) = [(2285, 2), (2286, 2), (2287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum070 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum071 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum072 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum070 (mem011 Elkies28.K28R011.datum070 hm0) ⟨2285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum071 (mem011 Elkies28.K28R011.datum071 hm1) ⟨2286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum072 (mem011 Elkies28.K28R011.datum072 hm2) ⟨2287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134025

namespace Row134026
local instance : Fact (Nat.Prime 20113) := ⟨Elkies28.K28R011.datum074.prime⟩
noncomputable def split : SplitData 20113 where
  t0 := Elkies28.K28R011.datum074.translatedRoot
  t1 := Elkies28.K28R011.datum075.translatedRoot
  t2 := Elkies28.K28R011.datum076.translatedRoot
  exponent := Elkies28.K28R011.datum074.exponent
  root0 := Elkies28.K28R011.datum074.root
  root1 := Elkies28.K28R011.datum075.root
  root2 := Elkies28.K28R011.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2289, by decide⟩ ⟨2290, by decide⟩ ⟨2291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134026) = [(2289, 2), (2290, 2), (2291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum074 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum075 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum076 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum074 (mem011 Elkies28.K28R011.datum074 hm0) ⟨2289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum075 (mem011 Elkies28.K28R011.datum075 hm1) ⟨2290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum076 (mem011 Elkies28.K28R011.datum076 hm2) ⟨2291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134026

namespace Row134027
local instance : Fact (Nat.Prime 20117) := ⟨Elkies28.K28R011.datum077.prime⟩
noncomputable def split : SplitData 20117 where
  t0 := Elkies28.K28R011.datum077.translatedRoot
  t1 := Elkies28.K28R011.datum078.translatedRoot
  t2 := Elkies28.K28R011.datum079.translatedRoot
  exponent := Elkies28.K28R011.datum077.exponent
  root0 := Elkies28.K28R011.datum077.root
  root1 := Elkies28.K28R011.datum078.root
  root2 := Elkies28.K28R011.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2292, by decide⟩ ⟨2293, by decide⟩ ⟨2294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134027) = [(2292, 2), (2293, 2), (2294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum077 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum078 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum079 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum077 (mem011 Elkies28.K28R011.datum077 hm0) ⟨2292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum078 (mem011 Elkies28.K28R011.datum078 hm1) ⟨2293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum079 (mem011 Elkies28.K28R011.datum079 hm2) ⟨2294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134027

namespace Row134028
local instance : Fact (Nat.Prime 20123) := ⟨Elkies28.K28R011.datum080.prime⟩
noncomputable def split : SplitData 20123 where
  t0 := Elkies28.K28R011.datum080.translatedRoot
  t1 := Elkies28.K28R011.datum081.translatedRoot
  t2 := Elkies28.K28R011.datum082.translatedRoot
  exponent := Elkies28.K28R011.datum080.exponent
  root0 := Elkies28.K28R011.datum080.root
  root1 := Elkies28.K28R011.datum081.root
  root2 := Elkies28.K28R011.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2295, by decide⟩ ⟨2296, by decide⟩ ⟨2297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134028) = [(2295, 2), (2296, 2), (2297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum080 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum081 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum082 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum080 (mem011 Elkies28.K28R011.datum080 hm0) ⟨2295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum081 (mem011 Elkies28.K28R011.datum081 hm1) ⟨2296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum082 (mem011 Elkies28.K28R011.datum082 hm2) ⟨2297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134028

namespace Row134029
local instance : Fact (Nat.Prime 20231) := ⟨Elkies28.K28R011.datum091.prime⟩
noncomputable def split : SplitData 20231 where
  t0 := Elkies28.K28R011.datum091.translatedRoot
  t1 := Elkies28.K28R011.datum092.translatedRoot
  t2 := Elkies28.K28R011.datum093.translatedRoot
  exponent := Elkies28.K28R011.datum091.exponent
  root0 := Elkies28.K28R011.datum091.root
  root1 := Elkies28.K28R011.datum092.root
  root2 := Elkies28.K28R011.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2306, by decide⟩ ⟨2307, by decide⟩ ⟨2308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134029) = [(2306, 2), (2307, 2), (2308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum091 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum092 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum093 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum091 (mem011 Elkies28.K28R011.datum091 hm0) ⟨2306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum092 (mem011 Elkies28.K28R011.datum092 hm1) ⟨2307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum093 (mem011 Elkies28.K28R011.datum093 hm2) ⟨2308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134029

namespace Row134030
local instance : Fact (Nat.Prime 20261) := ⟨Elkies28.K28R011.datum095.prime⟩
noncomputable def split : SplitData 20261 where
  t0 := Elkies28.K28R011.datum095.translatedRoot
  t1 := Elkies28.K28R011.datum096.translatedRoot
  t2 := Elkies28.K28R011.datum097.translatedRoot
  exponent := Elkies28.K28R011.datum095.exponent
  root0 := Elkies28.K28R011.datum095.root
  root1 := Elkies28.K28R011.datum096.root
  root2 := Elkies28.K28R011.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2310, by decide⟩ ⟨2311, by decide⟩ ⟨2312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134030) = [(2310, 2), (2311, 2), (2312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum095 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum096 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum097 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum095 (mem011 Elkies28.K28R011.datum095 hm0) ⟨2310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum096 (mem011 Elkies28.K28R011.datum096 hm1) ⟨2311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum097 (mem011 Elkies28.K28R011.datum097 hm2) ⟨2312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134030

namespace Row134031
local instance : Fact (Nat.Prime 20323) := ⟨Elkies28.K28R011.datum100.prime⟩
noncomputable def split : SplitData 20323 where
  t0 := Elkies28.K28R011.datum100.translatedRoot
  t1 := Elkies28.K28R011.datum101.translatedRoot
  t2 := Elkies28.K28R011.datum102.translatedRoot
  exponent := Elkies28.K28R011.datum100.exponent
  root0 := Elkies28.K28R011.datum100.root
  root1 := Elkies28.K28R011.datum101.root
  root2 := Elkies28.K28R011.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2315, by decide⟩ ⟨2316, by decide⟩ ⟨2317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134031) = [(2315, 2), (2316, 2), (2317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum100 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum101 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum102 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum100 (mem011 Elkies28.K28R011.datum100 hm0) ⟨2315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum101 (mem011 Elkies28.K28R011.datum101 hm1) ⟨2316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum102 (mem011 Elkies28.K28R011.datum102 hm2) ⟨2317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134031

namespace Row134032
local instance : Fact (Nat.Prime 20639) := ⟨Elkies28.K28R011.datum122.prime⟩
noncomputable def split : SplitData 20639 where
  t0 := Elkies28.K28R011.datum122.translatedRoot
  t1 := Elkies28.K28R011.datum123.translatedRoot
  t2 := Elkies28.K28R011.datum124.translatedRoot
  exponent := Elkies28.K28R011.datum122.exponent
  root0 := Elkies28.K28R011.datum122.root
  root1 := Elkies28.K28R011.datum123.root
  root2 := Elkies28.K28R011.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2337, by decide⟩ ⟨2338, by decide⟩ ⟨2339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134032) = [(2337, 2), (2338, 2), (2339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum122 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum123 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum124 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum122 (mem011 Elkies28.K28R011.datum122 hm0) ⟨2337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum123 (mem011 Elkies28.K28R011.datum123 hm1) ⟨2338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum124 (mem011 Elkies28.K28R011.datum124 hm2) ⟨2339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134032

namespace Row134033
local instance : Fact (Nat.Prime 20681) := ⟨Elkies28.K28R011.datum125.prime⟩
noncomputable def split : SplitData 20681 where
  t0 := Elkies28.K28R011.datum125.translatedRoot
  t1 := Elkies28.K28R011.datum126.translatedRoot
  t2 := Elkies28.K28R011.datum127.translatedRoot
  exponent := Elkies28.K28R011.datum125.exponent
  root0 := Elkies28.K28R011.datum125.root
  root1 := Elkies28.K28R011.datum126.root
  root2 := Elkies28.K28R011.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2340, by decide⟩ ⟨2341, by decide⟩ ⟨2342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134033) = [(2340, 2), (2341, 2), (2342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum125 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum126 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum127 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum125 (mem011 Elkies28.K28R011.datum125 hm0) ⟨2340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum126 (mem011 Elkies28.K28R011.datum126 hm1) ⟨2341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum127 (mem011 Elkies28.K28R011.datum127 hm2) ⟨2342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134033

namespace Row134034
local instance : Fact (Nat.Prime 20897) := ⟨Elkies28.K28R011.datum139.prime⟩
noncomputable def split : SplitData 20897 where
  t0 := Elkies28.K28R011.datum139.translatedRoot
  t1 := Elkies28.K28R011.datum140.translatedRoot
  t2 := Elkies28.K28R011.datum141.translatedRoot
  exponent := Elkies28.K28R011.datum139.exponent
  root0 := Elkies28.K28R011.datum139.root
  root1 := Elkies28.K28R011.datum140.root
  root2 := Elkies28.K28R011.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2354, by decide⟩ ⟨2355, by decide⟩ ⟨2356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134034) = [(2354, 2), (2355, 2), (2356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum139 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum140 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum141 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum139 (mem011 Elkies28.K28R011.datum139 hm0) ⟨2354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum140 (mem011 Elkies28.K28R011.datum140 hm1) ⟨2355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum141 (mem011 Elkies28.K28R011.datum141 hm2) ⟨2356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134034

namespace Row134035
local instance : Fact (Nat.Prime 20939) := ⟨Elkies28.K28R011.datum144.prime⟩
noncomputable def split : SplitData 20939 where
  t0 := Elkies28.K28R011.datum144.translatedRoot
  t1 := Elkies28.K28R011.datum145.translatedRoot
  t2 := Elkies28.K28R011.datum146.translatedRoot
  exponent := Elkies28.K28R011.datum144.exponent
  root0 := Elkies28.K28R011.datum144.root
  root1 := Elkies28.K28R011.datum145.root
  root2 := Elkies28.K28R011.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2359, by decide⟩ ⟨2360, by decide⟩ ⟨2361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134035) = [(2359, 2), (2360, 2), (2361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum144 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum145 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum146 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum144 (mem011 Elkies28.K28R011.datum144 hm0) ⟨2359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum145 (mem011 Elkies28.K28R011.datum145 hm1) ⟨2360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum146 (mem011 Elkies28.K28R011.datum146 hm2) ⟨2361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134035

namespace Row134036
local instance : Fact (Nat.Prime 21013) := ⟨Elkies28.K28R011.datum152.prime⟩
noncomputable def split : SplitData 21013 where
  t0 := Elkies28.K28R011.datum152.translatedRoot
  t1 := Elkies28.K28R011.datum153.translatedRoot
  t2 := Elkies28.K28R011.datum154.translatedRoot
  exponent := Elkies28.K28R011.datum152.exponent
  root0 := Elkies28.K28R011.datum152.root
  root1 := Elkies28.K28R011.datum153.root
  root2 := Elkies28.K28R011.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2367, by decide⟩ ⟨2368, by decide⟩ ⟨2369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134036) = [(2367, 2), (2368, 2), (2369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum152 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum153 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum154 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum152 (mem011 Elkies28.K28R011.datum152 hm0) ⟨2367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum153 (mem011 Elkies28.K28R011.datum153 hm1) ⟨2368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum154 (mem011 Elkies28.K28R011.datum154 hm2) ⟨2369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134036

namespace Row134037
local instance : Fact (Nat.Prime 21023) := ⟨Elkies28.K28R011.datum157.prime⟩
noncomputable def split : SplitData 21023 where
  t0 := Elkies28.K28R011.datum157.translatedRoot
  t1 := Elkies28.K28R011.datum158.translatedRoot
  t2 := Elkies28.K28R011.datum159.translatedRoot
  exponent := Elkies28.K28R011.datum157.exponent
  root0 := Elkies28.K28R011.datum157.root
  root1 := Elkies28.K28R011.datum158.root
  root2 := Elkies28.K28R011.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2372, by decide⟩ ⟨2373, by decide⟩ ⟨2374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134037) = [(2372, 2), (2373, 2), (2374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum157 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum158 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum159 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum157 (mem011 Elkies28.K28R011.datum157 hm0) ⟨2372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum158 (mem011 Elkies28.K28R011.datum158 hm1) ⟨2373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum159 (mem011 Elkies28.K28R011.datum159 hm2) ⟨2374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134037

namespace Row134038
local instance : Fact (Nat.Prime 21067) := ⟨Elkies28.K28R011.datum160.prime⟩
noncomputable def split : SplitData 21067 where
  t0 := Elkies28.K28R011.datum160.translatedRoot
  t1 := Elkies28.K28R011.datum161.translatedRoot
  t2 := Elkies28.K28R011.datum162.translatedRoot
  exponent := Elkies28.K28R011.datum160.exponent
  root0 := Elkies28.K28R011.datum160.root
  root1 := Elkies28.K28R011.datum161.root
  root2 := Elkies28.K28R011.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2375, by decide⟩ ⟨2376, by decide⟩ ⟨2377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134038) = [(2375, 2), (2376, 2), (2377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum160 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum161 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum162 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum160 (mem011 Elkies28.K28R011.datum160 hm0) ⟨2375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum161 (mem011 Elkies28.K28R011.datum161 hm1) ⟨2376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum162 (mem011 Elkies28.K28R011.datum162 hm2) ⟨2377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134038

namespace Row134039
local instance : Fact (Nat.Prime 21157) := ⟨Elkies28.K28R011.datum166.prime⟩
noncomputable def split : SplitData 21157 where
  t0 := Elkies28.K28R011.datum166.translatedRoot
  t1 := Elkies28.K28R011.datum167.translatedRoot
  t2 := Elkies28.K28R011.datum168.translatedRoot
  exponent := Elkies28.K28R011.datum166.exponent
  root0 := Elkies28.K28R011.datum166.root
  root1 := Elkies28.K28R011.datum167.root
  root2 := Elkies28.K28R011.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2381, by decide⟩ ⟨2382, by decide⟩ ⟨2383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134039) = [(2381, 2), (2382, 2), (2383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum166 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum167 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum168 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum166 (mem011 Elkies28.K28R011.datum166 hm0) ⟨2381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum167 (mem011 Elkies28.K28R011.datum167 hm1) ⟨2382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum168 (mem011 Elkies28.K28R011.datum168 hm2) ⟨2383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134039

namespace Row134040
local instance : Fact (Nat.Prime 21211) := ⟨Elkies28.K28R011.datum172.prime⟩
noncomputable def split : SplitData 21211 where
  t0 := Elkies28.K28R011.datum172.translatedRoot
  t1 := Elkies28.K28R011.datum173.translatedRoot
  t2 := Elkies28.K28R011.datum174.translatedRoot
  exponent := Elkies28.K28R011.datum172.exponent
  root0 := Elkies28.K28R011.datum172.root
  root1 := Elkies28.K28R011.datum173.root
  root2 := Elkies28.K28R011.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2387, by decide⟩ ⟨2388, by decide⟩ ⟨2389, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134040) = [(2387, 2), (2388, 2), (2389, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum172 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum173 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum174 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum172 (mem011 Elkies28.K28R011.datum172 hm0) ⟨2387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum173 (mem011 Elkies28.K28R011.datum173 hm1) ⟨2388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum174 (mem011 Elkies28.K28R011.datum174 hm2) ⟨2389, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134040

namespace Row134041
local instance : Fact (Nat.Prime 21319) := ⟨Elkies28.K28R011.datum177.prime⟩
noncomputable def split : SplitData 21319 where
  t0 := Elkies28.K28R011.datum177.translatedRoot
  t1 := Elkies28.K28R011.datum178.translatedRoot
  t2 := Elkies28.K28R011.datum179.translatedRoot
  exponent := Elkies28.K28R011.datum177.exponent
  root0 := Elkies28.K28R011.datum177.root
  root1 := Elkies28.K28R011.datum178.root
  root2 := Elkies28.K28R011.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2392, by decide⟩ ⟨2393, by decide⟩ ⟨2394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134041) = [(2392, 2), (2393, 2), (2394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum177 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum178 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum179 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum177 (mem011 Elkies28.K28R011.datum177 hm0) ⟨2392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum178 (mem011 Elkies28.K28R011.datum178 hm1) ⟨2393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum179 (mem011 Elkies28.K28R011.datum179 hm2) ⟨2394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134041

namespace Row134042
local instance : Fact (Nat.Prime 21391) := ⟨Elkies28.K28R011.datum182.prime⟩
noncomputable def split : SplitData 21391 where
  t0 := Elkies28.K28R011.datum182.translatedRoot
  t1 := Elkies28.K28R011.datum183.translatedRoot
  t2 := Elkies28.K28R011.datum184.translatedRoot
  exponent := Elkies28.K28R011.datum182.exponent
  root0 := Elkies28.K28R011.datum182.root
  root1 := Elkies28.K28R011.datum183.root
  root2 := Elkies28.K28R011.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2397, by decide⟩ ⟨2398, by decide⟩ ⟨2399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134042) = [(2397, 2), (2398, 2), (2399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum182 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum183 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum184 ∈ Elkies28.K28C011.rawData := by simp [Elkies28.K28C011.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum182 (mem011 Elkies28.K28R011.datum182 hm0) ⟨2397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum183 (mem011 Elkies28.K28R011.datum183 hm1) ⟨2398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum184 (mem011 Elkies28.K28R011.datum184 hm2) ⟨2399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134042

namespace Row134043
local instance : Fact (Nat.Prime 21397) := ⟨Elkies28.K28R011.datum185.prime⟩
noncomputable def split : SplitData 21397 where
  t0 := Elkies28.K28R011.datum185.translatedRoot
  t1 := Elkies28.K28R011.datum186.translatedRoot
  t2 := Elkies28.K28R011.datum187.translatedRoot
  exponent := Elkies28.K28R011.datum185.exponent
  root0 := Elkies28.K28R011.datum185.root
  root1 := Elkies28.K28R011.datum186.root
  root2 := Elkies28.K28R011.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2400, by decide⟩ ⟨2401, by decide⟩ ⟨2402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134043) = [(2400, 2), (2401, 2), (2402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum185 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum186 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum187 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum185 (mem012 Elkies28.K28R011.datum185 hm0) ⟨2400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum186 (mem012 Elkies28.K28R011.datum186 hm1) ⟨2401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum187 (mem012 Elkies28.K28R011.datum187 hm2) ⟨2402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134043

namespace Row134044
local instance : Fact (Nat.Prime 21499) := ⟨Elkies28.K28R011.datum193.prime⟩
noncomputable def split : SplitData 21499 where
  t0 := Elkies28.K28R011.datum193.translatedRoot
  t1 := Elkies28.K28R011.datum194.translatedRoot
  t2 := Elkies28.K28R011.datum195.translatedRoot
  exponent := Elkies28.K28R011.datum193.exponent
  root0 := Elkies28.K28R011.datum193.root
  root1 := Elkies28.K28R011.datum194.root
  root2 := Elkies28.K28R011.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨2408, by decide⟩ ⟨2409, by decide⟩ ⟨2410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134044) = [(2408, 2), (2409, 2), (2410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum193 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum194 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R011.datum195 ∈ Elkies28.K28C012.rawData := by simp [Elkies28.K28C012.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R011.datum193 (mem012 Elkies28.K28R011.datum193 hm0) ⟨2408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum194 (mem012 Elkies28.K28R011.datum194 hm1) ⟨2409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R011.datum195 (mem012 Elkies28.K28R011.datum195 hm2) ⟨2410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134044

def part000 : List (Fin 149155) := [rowFin 133945, rowFin 133946, rowFin 133947, rowFin 133948, rowFin 133949, rowFin 133950, rowFin 133951, rowFin 133952, rowFin 133953, rowFin 133954]

def part001 : List (Fin 149155) := [rowFin 133955, rowFin 133956, rowFin 133957, rowFin 133958, rowFin 133959, rowFin 133960, rowFin 133961, rowFin 133962, rowFin 133963, rowFin 133964]

def part002 : List (Fin 149155) := [rowFin 133965, rowFin 133966, rowFin 133967, rowFin 133968, rowFin 133969, rowFin 133970, rowFin 133971, rowFin 133972, rowFin 133973, rowFin 133974]

def part003 : List (Fin 149155) := [rowFin 133975, rowFin 133976, rowFin 133977, rowFin 133978, rowFin 133979, rowFin 133980, rowFin 133981, rowFin 133982, rowFin 133983, rowFin 133984]

def part004 : List (Fin 149155) := [rowFin 133985, rowFin 133986, rowFin 133987, rowFin 133988, rowFin 133989, rowFin 133990, rowFin 133991, rowFin 133992, rowFin 133993, rowFin 133994]

def part005 : List (Fin 149155) := [rowFin 133995, rowFin 133996, rowFin 133997, rowFin 133998, rowFin 133999, rowFin 134000, rowFin 134001, rowFin 134002, rowFin 134003, rowFin 134004]

def part006 : List (Fin 149155) := [rowFin 134005, rowFin 134006, rowFin 134007, rowFin 134008, rowFin 134009, rowFin 134010, rowFin 134011, rowFin 134012, rowFin 134013, rowFin 134014]

def part007 : List (Fin 149155) := [rowFin 134015, rowFin 134016, rowFin 134017, rowFin 134018, rowFin 134019, rowFin 134020, rowFin 134021, rowFin 134022, rowFin 134023, rowFin 134024]

def part008 : List (Fin 149155) := [rowFin 134025, rowFin 134026, rowFin 134027, rowFin 134028, rowFin 134029, rowFin 134030, rowFin 134031, rowFin 134032, rowFin 134033, rowFin 134034]

def part009 : List (Fin 149155) := [rowFin 134035, rowFin 134036, rowFin 134037, rowFin 134038, rowFin 134039, rowFin 134040, rowFin 134041, rowFin 134042, rowFin 134043, rowFin 134044]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133945.done (And.intro Row133946.done (And.intro Row133947.done (And.intro Row133948.done (And.intro Row133949.done (And.intro Row133950.done (And.intro Row133951.done (And.intro Row133952.done (And.intro Row133953.done (Row133954.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133955.done (And.intro Row133956.done (And.intro Row133957.done (And.intro Row133958.done (And.intro Row133959.done (And.intro Row133960.done (And.intro Row133961.done (And.intro Row133962.done (And.intro Row133963.done (Row133964.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133965.done (And.intro Row133966.done (And.intro Row133967.done (And.intro Row133968.done (And.intro Row133969.done (And.intro Row133970.done (And.intro Row133971.done (And.intro Row133972.done (And.intro Row133973.done (Row133974.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133975.done (And.intro Row133976.done (And.intro Row133977.done (And.intro Row133978.done (And.intro Row133979.done (And.intro Row133980.done (And.intro Row133981.done (And.intro Row133982.done (And.intro Row133983.done (Row133984.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133985.done (And.intro Row133986.done (And.intro Row133987.done (And.intro Row133988.done (And.intro Row133989.done (And.intro Row133990.done (And.intro Row133991.done (And.intro Row133992.done (And.intro Row133993.done (Row133994.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row133995.done (And.intro Row133996.done (And.intro Row133997.done (And.intro Row133998.done (And.intro Row133999.done (And.intro Row134000.done (And.intro Row134001.done (And.intro Row134002.done (And.intro Row134003.done (Row134004.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134005.done (And.intro Row134006.done (And.intro Row134007.done (And.intro Row134008.done (And.intro Row134009.done (And.intro Row134010.done (And.intro Row134011.done (And.intro Row134012.done (And.intro Row134013.done (Row134014.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134015.done (And.intro Row134016.done (And.intro Row134017.done (And.intro Row134018.done (And.intro Row134019.done (And.intro Row134020.done (And.intro Row134021.done (And.intro Row134022.done (And.intro Row134023.done (Row134024.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134025.done (And.intro Row134026.done (And.intro Row134027.done (And.intro Row134028.done (And.intro Row134029.done (And.intro Row134030.done (And.intro Row134031.done (And.intro Row134032.done (And.intro Row134033.done (Row134034.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134035.done (And.intro Row134036.done (And.intro Row134037.done (And.intro Row134038.done (And.intro Row134039.done (And.intro Row134040.done (And.intro Row134041.done (And.intro Row134042.done (And.intro Row134043.done (Row134044.done)))))))))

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
end Elkies28.ScalarShards.G003
