import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z013

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G102
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem303 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C303.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N037.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

private lemma mem304 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C304.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))

private lemma mem305 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C305.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem306 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C306.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N038.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row143748
local instance : Fact (Nat.Prime 759881) := ⟨Elkies28.K28Z013.datum294.prime⟩
noncomputable def split : SplitData 759881 where
  t0 := Elkies28.K28Z013.datum294.translatedRoot
  t1 := Elkies28.K28Z013.datum295.translatedRoot
  t2 := Elkies28.K28Z013.datum296.translatedRoot
  exponent := Elkies28.K28Z013.datum294.exponent
  root0 := Elkies28.K28Z013.datum294.root
  root1 := Elkies28.K28Z013.datum295.root
  root2 := Elkies28.K28Z013.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60711, by decide⟩ ⟨60712, by decide⟩ ⟨60713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143748) = [(60711, 2), (60712, 2), (60713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum294 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum295 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum296 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum294 (mem303 Elkies28.K28Z013.datum294 hm0) ⟨60711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum295 (mem303 Elkies28.K28Z013.datum295 hm1) ⟨60712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum296 (mem303 Elkies28.K28Z013.datum296 hm2) ⟨60713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143748

namespace Row143749
local instance : Fact (Nat.Prime 759947) := ⟨Elkies28.K28Z013.datum299.prime⟩
noncomputable def split : SplitData 759947 where
  t0 := Elkies28.K28Z013.datum299.translatedRoot
  t1 := Elkies28.K28Z013.datum300.translatedRoot
  t2 := Elkies28.K28Z013.datum301.translatedRoot
  exponent := Elkies28.K28Z013.datum299.exponent
  root0 := Elkies28.K28Z013.datum299.root
  root1 := Elkies28.K28Z013.datum300.root
  root2 := Elkies28.K28Z013.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60716, by decide⟩ ⟨60717, by decide⟩ ⟨60718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143749) = [(60716, 2), (60717, 2), (60718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum299 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum300 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum301 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum299 (mem303 Elkies28.K28Z013.datum299 hm0) ⟨60716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum300 (mem303 Elkies28.K28Z013.datum300 hm1) ⟨60717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum301 (mem303 Elkies28.K28Z013.datum301 hm2) ⟨60718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143749

namespace Row143750
local instance : Fact (Nat.Prime 759953) := ⟨Elkies28.K28Z013.datum302.prime⟩
noncomputable def split : SplitData 759953 where
  t0 := Elkies28.K28Z013.datum302.translatedRoot
  t1 := Elkies28.K28Z013.datum303.translatedRoot
  t2 := Elkies28.K28Z013.datum304.translatedRoot
  exponent := Elkies28.K28Z013.datum302.exponent
  root0 := Elkies28.K28Z013.datum302.root
  root1 := Elkies28.K28Z013.datum303.root
  root2 := Elkies28.K28Z013.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60719, by decide⟩ ⟨60720, by decide⟩ ⟨60721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143750) = [(60719, 2), (60720, 2), (60721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum302 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum303 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum304 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum302 (mem303 Elkies28.K28Z013.datum302 hm0) ⟨60719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum303 (mem303 Elkies28.K28Z013.datum303 hm1) ⟨60720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum304 (mem303 Elkies28.K28Z013.datum304 hm2) ⟨60721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143750

namespace Row143751
local instance : Fact (Nat.Prime 759959) := ⟨Elkies28.K28Z013.datum305.prime⟩
noncomputable def split : SplitData 759959 where
  t0 := Elkies28.K28Z013.datum305.translatedRoot
  t1 := Elkies28.K28Z013.datum306.translatedRoot
  t2 := Elkies28.K28Z013.datum307.translatedRoot
  exponent := Elkies28.K28Z013.datum305.exponent
  root0 := Elkies28.K28Z013.datum305.root
  root1 := Elkies28.K28Z013.datum306.root
  root2 := Elkies28.K28Z013.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60722, by decide⟩ ⟨60723, by decide⟩ ⟨60724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143751) = [(60722, 2), (60723, 2), (60724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum305 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum306 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum307 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum305 (mem303 Elkies28.K28Z013.datum305 hm0) ⟨60722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum306 (mem303 Elkies28.K28Z013.datum306 hm1) ⟨60723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum307 (mem303 Elkies28.K28Z013.datum307 hm2) ⟨60724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143751

namespace Row143752
local instance : Fact (Nat.Prime 759973) := ⟨Elkies28.K28Z013.datum308.prime⟩
noncomputable def split : SplitData 759973 where
  t0 := Elkies28.K28Z013.datum308.translatedRoot
  t1 := Elkies28.K28Z013.datum309.translatedRoot
  t2 := Elkies28.K28Z013.datum310.translatedRoot
  exponent := Elkies28.K28Z013.datum308.exponent
  root0 := Elkies28.K28Z013.datum308.root
  root1 := Elkies28.K28Z013.datum309.root
  root2 := Elkies28.K28Z013.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60725, by decide⟩ ⟨60726, by decide⟩ ⟨60727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143752) = [(60725, 2), (60726, 2), (60727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum308 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum309 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum310 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum308 (mem303 Elkies28.K28Z013.datum308 hm0) ⟨60725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum309 (mem303 Elkies28.K28Z013.datum309 hm1) ⟨60726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum310 (mem303 Elkies28.K28Z013.datum310 hm2) ⟨60727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143752

namespace Row143753
local instance : Fact (Nat.Prime 760129) := ⟨Elkies28.K28Z013.datum316.prime⟩
noncomputable def split : SplitData 760129 where
  t0 := Elkies28.K28Z013.datum316.translatedRoot
  t1 := Elkies28.K28Z013.datum317.translatedRoot
  t2 := Elkies28.K28Z013.datum318.translatedRoot
  exponent := Elkies28.K28Z013.datum316.exponent
  root0 := Elkies28.K28Z013.datum316.root
  root1 := Elkies28.K28Z013.datum317.root
  root2 := Elkies28.K28Z013.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60733, by decide⟩ ⟨60734, by decide⟩ ⟨60735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143753) = [(60733, 2), (60734, 2), (60735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum316 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum317 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum318 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum316 (mem303 Elkies28.K28Z013.datum316 hm0) ⟨60733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum317 (mem303 Elkies28.K28Z013.datum317 hm1) ⟨60734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum318 (mem303 Elkies28.K28Z013.datum318 hm2) ⟨60735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143753

namespace Row143754
local instance : Fact (Nat.Prime 760147) := ⟨Elkies28.K28Z013.datum319.prime⟩
noncomputable def split : SplitData 760147 where
  t0 := Elkies28.K28Z013.datum319.translatedRoot
  t1 := Elkies28.K28Z013.datum320.translatedRoot
  t2 := Elkies28.K28Z013.datum321.translatedRoot
  exponent := Elkies28.K28Z013.datum319.exponent
  root0 := Elkies28.K28Z013.datum319.root
  root1 := Elkies28.K28Z013.datum320.root
  root2 := Elkies28.K28Z013.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60736, by decide⟩ ⟨60737, by decide⟩ ⟨60738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143754) = [(60736, 2), (60737, 2), (60738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum319 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum320 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum321 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum319 (mem303 Elkies28.K28Z013.datum319 hm0) ⟨60736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum320 (mem303 Elkies28.K28Z013.datum320 hm1) ⟨60737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum321 (mem303 Elkies28.K28Z013.datum321 hm2) ⟨60738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143754

namespace Row143755
local instance : Fact (Nat.Prime 760297) := ⟨Elkies28.K28Z013.datum332.prime⟩
noncomputable def split : SplitData 760297 where
  t0 := Elkies28.K28Z013.datum332.translatedRoot
  t1 := Elkies28.K28Z013.datum333.translatedRoot
  t2 := Elkies28.K28Z013.datum334.translatedRoot
  exponent := Elkies28.K28Z013.datum332.exponent
  root0 := Elkies28.K28Z013.datum332.root
  root1 := Elkies28.K28Z013.datum333.root
  root2 := Elkies28.K28Z013.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60749, by decide⟩ ⟨60750, by decide⟩ ⟨60751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143755) = [(60749, 2), (60750, 2), (60751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum332 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum333 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum334 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum332 (mem303 Elkies28.K28Z013.datum332 hm0) ⟨60749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum333 (mem303 Elkies28.K28Z013.datum333 hm1) ⟨60750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum334 (mem303 Elkies28.K28Z013.datum334 hm2) ⟨60751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143755

namespace Row143756
local instance : Fact (Nat.Prime 760301) := ⟨Elkies28.K28Z013.datum335.prime⟩
noncomputable def split : SplitData 760301 where
  t0 := Elkies28.K28Z013.datum335.translatedRoot
  t1 := Elkies28.K28Z013.datum336.translatedRoot
  t2 := Elkies28.K28Z013.datum337.translatedRoot
  exponent := Elkies28.K28Z013.datum335.exponent
  root0 := Elkies28.K28Z013.datum335.root
  root1 := Elkies28.K28Z013.datum336.root
  root2 := Elkies28.K28Z013.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60752, by decide⟩ ⟨60753, by decide⟩ ⟨60754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143756) = [(60752, 2), (60753, 2), (60754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum335 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum336 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum337 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum335 (mem303 Elkies28.K28Z013.datum335 hm0) ⟨60752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum336 (mem303 Elkies28.K28Z013.datum336 hm1) ⟨60753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum337 (mem303 Elkies28.K28Z013.datum337 hm2) ⟨60754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143756

namespace Row143757
local instance : Fact (Nat.Prime 760411) := ⟨Elkies28.K28Z013.datum340.prime⟩
noncomputable def split : SplitData 760411 where
  t0 := Elkies28.K28Z013.datum340.translatedRoot
  t1 := Elkies28.K28Z013.datum341.translatedRoot
  t2 := Elkies28.K28Z013.datum342.translatedRoot
  exponent := Elkies28.K28Z013.datum340.exponent
  root0 := Elkies28.K28Z013.datum340.root
  root1 := Elkies28.K28Z013.datum341.root
  root2 := Elkies28.K28Z013.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60757, by decide⟩ ⟨60758, by decide⟩ ⟨60759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143757) = [(60757, 2), (60758, 2), (60759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum340 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum341 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum342 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum340 (mem303 Elkies28.K28Z013.datum340 hm0) ⟨60757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum341 (mem303 Elkies28.K28Z013.datum341 hm1) ⟨60758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum342 (mem303 Elkies28.K28Z013.datum342 hm2) ⟨60759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143757

namespace Row143758
local instance : Fact (Nat.Prime 760579) := ⟨Elkies28.K28Z013.datum353.prime⟩
noncomputable def split : SplitData 760579 where
  t0 := Elkies28.K28Z013.datum353.translatedRoot
  t1 := Elkies28.K28Z013.datum354.translatedRoot
  t2 := Elkies28.K28Z013.datum355.translatedRoot
  exponent := Elkies28.K28Z013.datum353.exponent
  root0 := Elkies28.K28Z013.datum353.root
  root1 := Elkies28.K28Z013.datum354.root
  root2 := Elkies28.K28Z013.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60770, by decide⟩ ⟨60771, by decide⟩ ⟨60772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143758) = [(60770, 2), (60771, 2), (60772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum353 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum354 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum355 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum353 (mem303 Elkies28.K28Z013.datum353 hm0) ⟨60770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum354 (mem303 Elkies28.K28Z013.datum354 hm1) ⟨60771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum355 (mem303 Elkies28.K28Z013.datum355 hm2) ⟨60772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143758

namespace Row143759
local instance : Fact (Nat.Prime 760759) := ⟨Elkies28.K28Z013.datum362.prime⟩
noncomputable def split : SplitData 760759 where
  t0 := Elkies28.K28Z013.datum362.translatedRoot
  t1 := Elkies28.K28Z013.datum363.translatedRoot
  t2 := Elkies28.K28Z013.datum364.translatedRoot
  exponent := Elkies28.K28Z013.datum362.exponent
  root0 := Elkies28.K28Z013.datum362.root
  root1 := Elkies28.K28Z013.datum363.root
  root2 := Elkies28.K28Z013.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60779, by decide⟩ ⟨60780, by decide⟩ ⟨60781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143759) = [(60779, 2), (60780, 2), (60781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum362 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum363 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum364 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum362 (mem303 Elkies28.K28Z013.datum362 hm0) ⟨60779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum363 (mem303 Elkies28.K28Z013.datum363 hm1) ⟨60780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum364 (mem303 Elkies28.K28Z013.datum364 hm2) ⟨60781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143759

namespace Row143760
local instance : Fact (Nat.Prime 760951) := ⟨Elkies28.K28Z013.datum374.prime⟩
noncomputable def split : SplitData 760951 where
  t0 := Elkies28.K28Z013.datum374.translatedRoot
  t1 := Elkies28.K28Z013.datum375.translatedRoot
  t2 := Elkies28.K28Z013.datum376.translatedRoot
  exponent := Elkies28.K28Z013.datum374.exponent
  root0 := Elkies28.K28Z013.datum374.root
  root1 := Elkies28.K28Z013.datum375.root
  root2 := Elkies28.K28Z013.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60791, by decide⟩ ⟨60792, by decide⟩ ⟨60793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143760) = [(60791, 2), (60792, 2), (60793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum374 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum375 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum376 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum374 (mem303 Elkies28.K28Z013.datum374 hm0) ⟨60791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum375 (mem303 Elkies28.K28Z013.datum375 hm1) ⟨60792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum376 (mem303 Elkies28.K28Z013.datum376 hm2) ⟨60793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143760

namespace Row143761
local instance : Fact (Nat.Prime 761069) := ⟨Elkies28.K28Z013.datum380.prime⟩
noncomputable def split : SplitData 761069 where
  t0 := Elkies28.K28Z013.datum380.translatedRoot
  t1 := Elkies28.K28Z013.datum381.translatedRoot
  t2 := Elkies28.K28Z013.datum382.translatedRoot
  exponent := Elkies28.K28Z013.datum380.exponent
  root0 := Elkies28.K28Z013.datum380.root
  root1 := Elkies28.K28Z013.datum381.root
  root2 := Elkies28.K28Z013.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60797, by decide⟩ ⟨60798, by decide⟩ ⟨60799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143761) = [(60797, 2), (60798, 2), (60799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum380 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum381 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum382 ∈ Elkies28.K28C303.rawData := by simp [Elkies28.K28C303.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum380 (mem303 Elkies28.K28Z013.datum380 hm0) ⟨60797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum381 (mem303 Elkies28.K28Z013.datum381 hm1) ⟨60798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum382 (mem303 Elkies28.K28Z013.datum382 hm2) ⟨60799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143761

namespace Row143762
local instance : Fact (Nat.Prime 761249) := ⟨Elkies28.K28Z013.datum390.prime⟩
noncomputable def split : SplitData 761249 where
  t0 := Elkies28.K28Z013.datum390.translatedRoot
  t1 := Elkies28.K28Z013.datum391.translatedRoot
  t2 := Elkies28.K28Z013.datum392.translatedRoot
  exponent := Elkies28.K28Z013.datum390.exponent
  root0 := Elkies28.K28Z013.datum390.root
  root1 := Elkies28.K28Z013.datum391.root
  root2 := Elkies28.K28Z013.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60807, by decide⟩ ⟨60808, by decide⟩ ⟨60809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143762) = [(60807, 2), (60808, 2), (60809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum390 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum391 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum392 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum390 (mem304 Elkies28.K28Z013.datum390 hm0) ⟨60807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum391 (mem304 Elkies28.K28Z013.datum391 hm1) ⟨60808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum392 (mem304 Elkies28.K28Z013.datum392 hm2) ⟨60809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143762

namespace Row143763
local instance : Fact (Nat.Prime 761261) := ⟨Elkies28.K28Z013.datum393.prime⟩
noncomputable def split : SplitData 761261 where
  t0 := Elkies28.K28Z013.datum393.translatedRoot
  t1 := Elkies28.K28Z013.datum394.translatedRoot
  t2 := Elkies28.K28Z013.datum395.translatedRoot
  exponent := Elkies28.K28Z013.datum393.exponent
  root0 := Elkies28.K28Z013.datum393.root
  root1 := Elkies28.K28Z013.datum394.root
  root2 := Elkies28.K28Z013.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60810, by decide⟩ ⟨60811, by decide⟩ ⟨60812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143763) = [(60810, 2), (60811, 2), (60812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum393 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum394 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum395 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum393 (mem304 Elkies28.K28Z013.datum393 hm0) ⟨60810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum394 (mem304 Elkies28.K28Z013.datum394 hm1) ⟨60811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum395 (mem304 Elkies28.K28Z013.datum395 hm2) ⟨60812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143763

namespace Row143764
local instance : Fact (Nat.Prime 761291) := ⟨Elkies28.K28Z013.datum397.prime⟩
noncomputable def split : SplitData 761291 where
  t0 := Elkies28.K28Z013.datum397.translatedRoot
  t1 := Elkies28.K28Z013.datum398.translatedRoot
  t2 := Elkies28.K28Z013.datum399.translatedRoot
  exponent := Elkies28.K28Z013.datum397.exponent
  root0 := Elkies28.K28Z013.datum397.root
  root1 := Elkies28.K28Z013.datum398.root
  root2 := Elkies28.K28Z013.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60814, by decide⟩ ⟨60815, by decide⟩ ⟨60816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143764) = [(60814, 2), (60815, 2), (60816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum397 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum398 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum399 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum397 (mem304 Elkies28.K28Z013.datum397 hm0) ⟨60814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum398 (mem304 Elkies28.K28Z013.datum398 hm1) ⟨60815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum399 (mem304 Elkies28.K28Z013.datum399 hm2) ⟨60816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143764

namespace Row143765
local instance : Fact (Nat.Prime 761357) := ⟨Elkies28.K28Z013.datum403.prime⟩
noncomputable def split : SplitData 761357 where
  t0 := Elkies28.K28Z013.datum403.translatedRoot
  t1 := Elkies28.K28Z013.datum404.translatedRoot
  t2 := Elkies28.K28Z013.datum405.translatedRoot
  exponent := Elkies28.K28Z013.datum403.exponent
  root0 := Elkies28.K28Z013.datum403.root
  root1 := Elkies28.K28Z013.datum404.root
  root2 := Elkies28.K28Z013.datum405.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60820, by decide⟩ ⟨60821, by decide⟩ ⟨60822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143765) = [(60820, 2), (60821, 2), (60822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum403 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum404 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum405 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum403 (mem304 Elkies28.K28Z013.datum403 hm0) ⟨60820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum404 (mem304 Elkies28.K28Z013.datum404 hm1) ⟨60821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum405 (mem304 Elkies28.K28Z013.datum405 hm2) ⟨60822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143765

namespace Row143766
local instance : Fact (Nat.Prime 761417) := ⟨Elkies28.K28Z013.datum411.prime⟩
noncomputable def split : SplitData 761417 where
  t0 := Elkies28.K28Z013.datum411.translatedRoot
  t1 := Elkies28.K28Z013.datum412.translatedRoot
  t2 := Elkies28.K28Z013.datum413.translatedRoot
  exponent := Elkies28.K28Z013.datum411.exponent
  root0 := Elkies28.K28Z013.datum411.root
  root1 := Elkies28.K28Z013.datum412.root
  root2 := Elkies28.K28Z013.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60828, by decide⟩ ⟨60829, by decide⟩ ⟨60830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143766) = [(60828, 2), (60829, 2), (60830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum411 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum412 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum413 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum411 (mem304 Elkies28.K28Z013.datum411 hm0) ⟨60828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum412 (mem304 Elkies28.K28Z013.datum412 hm1) ⟨60829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum413 (mem304 Elkies28.K28Z013.datum413 hm2) ⟨60830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143766

namespace Row143767
local instance : Fact (Nat.Prime 761471) := ⟨Elkies28.K28Z013.datum417.prime⟩
noncomputable def split : SplitData 761471 where
  t0 := Elkies28.K28Z013.datum417.translatedRoot
  t1 := Elkies28.K28Z013.datum418.translatedRoot
  t2 := Elkies28.K28Z013.datum419.translatedRoot
  exponent := Elkies28.K28Z013.datum417.exponent
  root0 := Elkies28.K28Z013.datum417.root
  root1 := Elkies28.K28Z013.datum418.root
  root2 := Elkies28.K28Z013.datum419.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60834, by decide⟩ ⟨60835, by decide⟩ ⟨60836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143767) = [(60834, 2), (60835, 2), (60836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum417 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum418 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum419 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum417 (mem304 Elkies28.K28Z013.datum417 hm0) ⟨60834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum418 (mem304 Elkies28.K28Z013.datum418 hm1) ⟨60835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum419 (mem304 Elkies28.K28Z013.datum419 hm2) ⟨60836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143767

namespace Row143768
local instance : Fact (Nat.Prime 761533) := ⟨Elkies28.K28Z013.datum423.prime⟩
noncomputable def split : SplitData 761533 where
  t0 := Elkies28.K28Z013.datum423.translatedRoot
  t1 := Elkies28.K28Z013.datum424.translatedRoot
  t2 := Elkies28.K28Z013.datum425.translatedRoot
  exponent := Elkies28.K28Z013.datum423.exponent
  root0 := Elkies28.K28Z013.datum423.root
  root1 := Elkies28.K28Z013.datum424.root
  root2 := Elkies28.K28Z013.datum425.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60840, by decide⟩ ⟨60841, by decide⟩ ⟨60842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143768) = [(60840, 2), (60841, 2), (60842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum423 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum424 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum425 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum423 (mem304 Elkies28.K28Z013.datum423 hm0) ⟨60840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum424 (mem304 Elkies28.K28Z013.datum424 hm1) ⟨60841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum425 (mem304 Elkies28.K28Z013.datum425 hm2) ⟨60842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143768

namespace Row143769
local instance : Fact (Nat.Prime 761731) := ⟨Elkies28.K28Z013.datum436.prime⟩
noncomputable def split : SplitData 761731 where
  t0 := Elkies28.K28Z013.datum436.translatedRoot
  t1 := Elkies28.K28Z013.datum437.translatedRoot
  t2 := Elkies28.K28Z013.datum438.translatedRoot
  exponent := Elkies28.K28Z013.datum436.exponent
  root0 := Elkies28.K28Z013.datum436.root
  root1 := Elkies28.K28Z013.datum437.root
  root2 := Elkies28.K28Z013.datum438.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60853, by decide⟩ ⟨60854, by decide⟩ ⟨60855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143769) = [(60853, 2), (60854, 2), (60855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum436 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum437 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum438 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum436 (mem304 Elkies28.K28Z013.datum436 hm0) ⟨60853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum437 (mem304 Elkies28.K28Z013.datum437 hm1) ⟨60854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum438 (mem304 Elkies28.K28Z013.datum438 hm2) ⟨60855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143769

namespace Row143770
local instance : Fact (Nat.Prime 761777) := ⟨Elkies28.K28Z013.datum440.prime⟩
noncomputable def split : SplitData 761777 where
  t0 := Elkies28.K28Z013.datum440.translatedRoot
  t1 := Elkies28.K28Z013.datum441.translatedRoot
  t2 := Elkies28.K28Z013.datum442.translatedRoot
  exponent := Elkies28.K28Z013.datum440.exponent
  root0 := Elkies28.K28Z013.datum440.root
  root1 := Elkies28.K28Z013.datum441.root
  root2 := Elkies28.K28Z013.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60857, by decide⟩ ⟨60858, by decide⟩ ⟨60859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143770) = [(60857, 2), (60858, 2), (60859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum440 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum441 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum442 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum440 (mem304 Elkies28.K28Z013.datum440 hm0) ⟨60857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum441 (mem304 Elkies28.K28Z013.datum441 hm1) ⟨60858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum442 (mem304 Elkies28.K28Z013.datum442 hm2) ⟨60859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143770

namespace Row143771
local instance : Fact (Nat.Prime 761833) := ⟨Elkies28.K28Z013.datum445.prime⟩
noncomputable def split : SplitData 761833 where
  t0 := Elkies28.K28Z013.datum445.translatedRoot
  t1 := Elkies28.K28Z013.datum446.translatedRoot
  t2 := Elkies28.K28Z013.datum447.translatedRoot
  exponent := Elkies28.K28Z013.datum445.exponent
  root0 := Elkies28.K28Z013.datum445.root
  root1 := Elkies28.K28Z013.datum446.root
  root2 := Elkies28.K28Z013.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60862, by decide⟩ ⟨60863, by decide⟩ ⟨60864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143771) = [(60862, 2), (60863, 2), (60864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum445 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum446 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum447 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum445 (mem304 Elkies28.K28Z013.datum445 hm0) ⟨60862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum446 (mem304 Elkies28.K28Z013.datum446 hm1) ⟨60863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum447 (mem304 Elkies28.K28Z013.datum447 hm2) ⟨60864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143771

namespace Row143772
local instance : Fact (Nat.Prime 761879) := ⟨Elkies28.K28Z013.datum450.prime⟩
noncomputable def split : SplitData 761879 where
  t0 := Elkies28.K28Z013.datum450.translatedRoot
  t1 := Elkies28.K28Z013.datum451.translatedRoot
  t2 := Elkies28.K28Z013.datum452.translatedRoot
  exponent := Elkies28.K28Z013.datum450.exponent
  root0 := Elkies28.K28Z013.datum450.root
  root1 := Elkies28.K28Z013.datum451.root
  root2 := Elkies28.K28Z013.datum452.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60867, by decide⟩ ⟨60868, by decide⟩ ⟨60869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143772) = [(60867, 2), (60868, 2), (60869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum450 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum451 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum452 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum450 (mem304 Elkies28.K28Z013.datum450 hm0) ⟨60867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum451 (mem304 Elkies28.K28Z013.datum451 hm1) ⟨60868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum452 (mem304 Elkies28.K28Z013.datum452 hm2) ⟨60869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143772

namespace Row143773
local instance : Fact (Nat.Prime 761983) := ⟨Elkies28.K28Z013.datum458.prime⟩
noncomputable def split : SplitData 761983 where
  t0 := Elkies28.K28Z013.datum458.translatedRoot
  t1 := Elkies28.K28Z013.datum459.translatedRoot
  t2 := Elkies28.K28Z013.datum460.translatedRoot
  exponent := Elkies28.K28Z013.datum458.exponent
  root0 := Elkies28.K28Z013.datum458.root
  root1 := Elkies28.K28Z013.datum459.root
  root2 := Elkies28.K28Z013.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60875, by decide⟩ ⟨60876, by decide⟩ ⟨60877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143773) = [(60875, 2), (60876, 2), (60877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum458 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum459 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum460 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum458 (mem304 Elkies28.K28Z013.datum458 hm0) ⟨60875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum459 (mem304 Elkies28.K28Z013.datum459 hm1) ⟨60876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum460 (mem304 Elkies28.K28Z013.datum460 hm2) ⟨60877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143773

namespace Row143774
local instance : Fact (Nat.Prime 762101) := ⟨Elkies28.K28Z013.datum468.prime⟩
noncomputable def split : SplitData 762101 where
  t0 := Elkies28.K28Z013.datum468.translatedRoot
  t1 := Elkies28.K28Z013.datum469.translatedRoot
  t2 := Elkies28.K28Z013.datum470.translatedRoot
  exponent := Elkies28.K28Z013.datum468.exponent
  root0 := Elkies28.K28Z013.datum468.root
  root1 := Elkies28.K28Z013.datum469.root
  root2 := Elkies28.K28Z013.datum470.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60885, by decide⟩ ⟨60886, by decide⟩ ⟨60887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143774) = [(60885, 2), (60886, 2), (60887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum468 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum469 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum470 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum468 (mem304 Elkies28.K28Z013.datum468 hm0) ⟨60885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum469 (mem304 Elkies28.K28Z013.datum469 hm1) ⟨60886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum470 (mem304 Elkies28.K28Z013.datum470 hm2) ⟨60887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143774

namespace Row143775
local instance : Fact (Nat.Prime 762187) := ⟨Elkies28.K28Z013.datum471.prime⟩
noncomputable def split : SplitData 762187 where
  t0 := Elkies28.K28Z013.datum471.translatedRoot
  t1 := Elkies28.K28Z013.datum472.translatedRoot
  t2 := Elkies28.K28Z013.datum473.translatedRoot
  exponent := Elkies28.K28Z013.datum471.exponent
  root0 := Elkies28.K28Z013.datum471.root
  root1 := Elkies28.K28Z013.datum472.root
  root2 := Elkies28.K28Z013.datum473.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60888, by decide⟩ ⟨60889, by decide⟩ ⟨60890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143775) = [(60888, 2), (60889, 2), (60890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum471 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum472 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum473 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum471 (mem304 Elkies28.K28Z013.datum471 hm0) ⟨60888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum472 (mem304 Elkies28.K28Z013.datum472 hm1) ⟨60889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum473 (mem304 Elkies28.K28Z013.datum473 hm2) ⟨60890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143775

namespace Row143776
local instance : Fact (Nat.Prime 762329) := ⟨Elkies28.K28Z013.datum478.prime⟩
noncomputable def split : SplitData 762329 where
  t0 := Elkies28.K28Z013.datum478.translatedRoot
  t1 := Elkies28.K28Z013.datum479.translatedRoot
  t2 := Elkies28.K28Z013.datum480.translatedRoot
  exponent := Elkies28.K28Z013.datum478.exponent
  root0 := Elkies28.K28Z013.datum478.root
  root1 := Elkies28.K28Z013.datum479.root
  root2 := Elkies28.K28Z013.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60895, by decide⟩ ⟨60896, by decide⟩ ⟨60897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143776) = [(60895, 2), (60896, 2), (60897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum478 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum479 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum480 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum478 (mem304 Elkies28.K28Z013.datum478 hm0) ⟨60895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum479 (mem304 Elkies28.K28Z013.datum479 hm1) ⟨60896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum480 (mem304 Elkies28.K28Z013.datum480 hm2) ⟨60897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143776

namespace Row143777
local instance : Fact (Nat.Prime 762401) := ⟨Elkies28.K28Z013.datum485.prime⟩
noncomputable def split : SplitData 762401 where
  t0 := Elkies28.K28Z013.datum485.translatedRoot
  t1 := Elkies28.K28Z013.datum486.translatedRoot
  t2 := Elkies28.K28Z013.datum487.translatedRoot
  exponent := Elkies28.K28Z013.datum485.exponent
  root0 := Elkies28.K28Z013.datum485.root
  root1 := Elkies28.K28Z013.datum486.root
  root2 := Elkies28.K28Z013.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60902, by decide⟩ ⟨60903, by decide⟩ ⟨60904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143777) = [(60902, 2), (60903, 2), (60904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum485 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum486 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum487 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum485 (mem304 Elkies28.K28Z013.datum485 hm0) ⟨60902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum486 (mem304 Elkies28.K28Z013.datum486 hm1) ⟨60903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum487 (mem304 Elkies28.K28Z013.datum487 hm2) ⟨60904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143777

namespace Row143778
local instance : Fact (Nat.Prime 762409) := ⟨Elkies28.K28Z013.datum488.prime⟩
noncomputable def split : SplitData 762409 where
  t0 := Elkies28.K28Z013.datum488.translatedRoot
  t1 := Elkies28.K28Z013.datum489.translatedRoot
  t2 := Elkies28.K28Z013.datum490.translatedRoot
  exponent := Elkies28.K28Z013.datum488.exponent
  root0 := Elkies28.K28Z013.datum488.root
  root1 := Elkies28.K28Z013.datum489.root
  root2 := Elkies28.K28Z013.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60905, by decide⟩ ⟨60906, by decide⟩ ⟨60907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143778) = [(60905, 2), (60906, 2), (60907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum488 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum489 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum490 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum488 (mem304 Elkies28.K28Z013.datum488 hm0) ⟨60905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum489 (mem304 Elkies28.K28Z013.datum489 hm1) ⟨60906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum490 (mem304 Elkies28.K28Z013.datum490 hm2) ⟨60907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143778

namespace Row143779
local instance : Fact (Nat.Prime 762499) := ⟨Elkies28.K28Z013.datum493.prime⟩
noncomputable def split : SplitData 762499 where
  t0 := Elkies28.K28Z013.datum493.translatedRoot
  t1 := Elkies28.K28Z013.datum494.translatedRoot
  t2 := Elkies28.K28Z013.datum495.translatedRoot
  exponent := Elkies28.K28Z013.datum493.exponent
  root0 := Elkies28.K28Z013.datum493.root
  root1 := Elkies28.K28Z013.datum494.root
  root2 := Elkies28.K28Z013.datum495.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60910, by decide⟩ ⟨60911, by decide⟩ ⟨60912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143779) = [(60910, 2), (60911, 2), (60912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum493 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum494 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum495 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum493 (mem304 Elkies28.K28Z013.datum493 hm0) ⟨60910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum494 (mem304 Elkies28.K28Z013.datum494 hm1) ⟨60911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum495 (mem304 Elkies28.K28Z013.datum495 hm2) ⟨60912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143779

namespace Row143780
local instance : Fact (Nat.Prime 762737) := ⟨Elkies28.K28Z013.datum504.prime⟩
noncomputable def split : SplitData 762737 where
  t0 := Elkies28.K28Z013.datum504.translatedRoot
  t1 := Elkies28.K28Z013.datum505.translatedRoot
  t2 := Elkies28.K28Z013.datum506.translatedRoot
  exponent := Elkies28.K28Z013.datum504.exponent
  root0 := Elkies28.K28Z013.datum504.root
  root1 := Elkies28.K28Z013.datum505.root
  root2 := Elkies28.K28Z013.datum506.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60921, by decide⟩ ⟨60922, by decide⟩ ⟨60923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143780) = [(60921, 2), (60922, 2), (60923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum504 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum505 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum506 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum504 (mem304 Elkies28.K28Z013.datum504 hm0) ⟨60921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum505 (mem304 Elkies28.K28Z013.datum505 hm1) ⟨60922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum506 (mem304 Elkies28.K28Z013.datum506 hm2) ⟨60923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143780

namespace Row143781
local instance : Fact (Nat.Prime 762743) := ⟨Elkies28.K28Z013.datum507.prime⟩
noncomputable def split : SplitData 762743 where
  t0 := Elkies28.K28Z013.datum507.translatedRoot
  t1 := Elkies28.K28Z013.datum508.translatedRoot
  t2 := Elkies28.K28Z013.datum509.translatedRoot
  exponent := Elkies28.K28Z013.datum507.exponent
  root0 := Elkies28.K28Z013.datum507.root
  root1 := Elkies28.K28Z013.datum508.root
  root2 := Elkies28.K28Z013.datum509.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60924, by decide⟩ ⟨60925, by decide⟩ ⟨60926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143781) = [(60924, 2), (60925, 2), (60926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum507 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum508 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum509 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum507 (mem304 Elkies28.K28Z013.datum507 hm0) ⟨60924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum508 (mem304 Elkies28.K28Z013.datum508 hm1) ⟨60925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum509 (mem304 Elkies28.K28Z013.datum509 hm2) ⟨60926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143781

namespace Row143782
local instance : Fact (Nat.Prime 762893) := ⟨Elkies28.K28Z013.datum515.prime⟩
noncomputable def split : SplitData 762893 where
  t0 := Elkies28.K28Z013.datum515.translatedRoot
  t1 := Elkies28.K28Z013.datum516.translatedRoot
  t2 := Elkies28.K28Z013.datum517.translatedRoot
  exponent := Elkies28.K28Z013.datum515.exponent
  root0 := Elkies28.K28Z013.datum515.root
  root1 := Elkies28.K28Z013.datum516.root
  root2 := Elkies28.K28Z013.datum517.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60932, by decide⟩ ⟨60933, by decide⟩ ⟨60934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143782) = [(60932, 2), (60933, 2), (60934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum515 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum516 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum517 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum515 (mem304 Elkies28.K28Z013.datum515 hm0) ⟨60932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum516 (mem304 Elkies28.K28Z013.datum516 hm1) ⟨60933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum517 (mem304 Elkies28.K28Z013.datum517 hm2) ⟨60934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143782

namespace Row143783
local instance : Fact (Nat.Prime 762899) := ⟨Elkies28.K28Z013.datum518.prime⟩
noncomputable def split : SplitData 762899 where
  t0 := Elkies28.K28Z013.datum518.translatedRoot
  t1 := Elkies28.K28Z013.datum519.translatedRoot
  t2 := Elkies28.K28Z013.datum520.translatedRoot
  exponent := Elkies28.K28Z013.datum518.exponent
  root0 := Elkies28.K28Z013.datum518.root
  root1 := Elkies28.K28Z013.datum519.root
  root2 := Elkies28.K28Z013.datum520.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60935, by decide⟩ ⟨60936, by decide⟩ ⟨60937, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143783) = [(60935, 2), (60936, 2), (60937, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum518 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum519 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum520 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum518 (mem304 Elkies28.K28Z013.datum518 hm0) ⟨60935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum519 (mem304 Elkies28.K28Z013.datum519 hm1) ⟨60936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum520 (mem304 Elkies28.K28Z013.datum520 hm2) ⟨60937, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143783

namespace Row143784
local instance : Fact (Nat.Prime 762959) := ⟨Elkies28.K28Z013.datum524.prime⟩
noncomputable def split : SplitData 762959 where
  t0 := Elkies28.K28Z013.datum524.translatedRoot
  t1 := Elkies28.K28Z013.datum525.translatedRoot
  t2 := Elkies28.K28Z013.datum526.translatedRoot
  exponent := Elkies28.K28Z013.datum524.exponent
  root0 := Elkies28.K28Z013.datum524.root
  root1 := Elkies28.K28Z013.datum525.root
  root2 := Elkies28.K28Z013.datum526.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60941, by decide⟩ ⟨60942, by decide⟩ ⟨60943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143784) = [(60941, 2), (60942, 2), (60943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum524 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum525 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum526 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum524 (mem304 Elkies28.K28Z013.datum524 hm0) ⟨60941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum525 (mem304 Elkies28.K28Z013.datum525 hm1) ⟨60942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum526 (mem304 Elkies28.K28Z013.datum526 hm2) ⟨60943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143784

namespace Row143785
local instance : Fact (Nat.Prime 763001) := ⟨Elkies28.K28Z013.datum528.prime⟩
noncomputable def split : SplitData 763001 where
  t0 := Elkies28.K28Z013.datum528.translatedRoot
  t1 := Elkies28.K28Z013.datum529.translatedRoot
  t2 := Elkies28.K28Z013.datum530.translatedRoot
  exponent := Elkies28.K28Z013.datum528.exponent
  root0 := Elkies28.K28Z013.datum528.root
  root1 := Elkies28.K28Z013.datum529.root
  root2 := Elkies28.K28Z013.datum530.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60945, by decide⟩ ⟨60946, by decide⟩ ⟨60947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143785) = [(60945, 2), (60946, 2), (60947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum528 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum529 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum530 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum528 (mem304 Elkies28.K28Z013.datum528 hm0) ⟨60945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum529 (mem304 Elkies28.K28Z013.datum529 hm1) ⟨60946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum530 (mem304 Elkies28.K28Z013.datum530 hm2) ⟨60947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143785

namespace Row143786
local instance : Fact (Nat.Prime 763027) := ⟨Elkies28.K28Z013.datum532.prime⟩
noncomputable def split : SplitData 763027 where
  t0 := Elkies28.K28Z013.datum532.translatedRoot
  t1 := Elkies28.K28Z013.datum533.translatedRoot
  t2 := Elkies28.K28Z013.datum534.translatedRoot
  exponent := Elkies28.K28Z013.datum532.exponent
  root0 := Elkies28.K28Z013.datum532.root
  root1 := Elkies28.K28Z013.datum533.root
  root2 := Elkies28.K28Z013.datum534.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60949, by decide⟩ ⟨60950, by decide⟩ ⟨60951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143786) = [(60949, 2), (60950, 2), (60951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum532 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum533 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum534 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum532 (mem304 Elkies28.K28Z013.datum532 hm0) ⟨60949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum533 (mem304 Elkies28.K28Z013.datum533 hm1) ⟨60950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum534 (mem304 Elkies28.K28Z013.datum534 hm2) ⟨60951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143786

namespace Row143787
local instance : Fact (Nat.Prime 763039) := ⟨Elkies28.K28Z013.datum536.prime⟩
noncomputable def split : SplitData 763039 where
  t0 := Elkies28.K28Z013.datum536.translatedRoot
  t1 := Elkies28.K28Z013.datum537.translatedRoot
  t2 := Elkies28.K28Z013.datum538.translatedRoot
  exponent := Elkies28.K28Z013.datum536.exponent
  root0 := Elkies28.K28Z013.datum536.root
  root1 := Elkies28.K28Z013.datum537.root
  root2 := Elkies28.K28Z013.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60953, by decide⟩ ⟨60954, by decide⟩ ⟨60955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143787) = [(60953, 2), (60954, 2), (60955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum536 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum537 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum538 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum536 (mem304 Elkies28.K28Z013.datum536 hm0) ⟨60953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum537 (mem304 Elkies28.K28Z013.datum537 hm1) ⟨60954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum538 (mem304 Elkies28.K28Z013.datum538 hm2) ⟨60955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143787

namespace Row143788
local instance : Fact (Nat.Prime 763067) := ⟨Elkies28.K28Z013.datum539.prime⟩
noncomputable def split : SplitData 763067 where
  t0 := Elkies28.K28Z013.datum539.translatedRoot
  t1 := Elkies28.K28Z013.datum540.translatedRoot
  t2 := Elkies28.K28Z013.datum541.translatedRoot
  exponent := Elkies28.K28Z013.datum539.exponent
  root0 := Elkies28.K28Z013.datum539.root
  root1 := Elkies28.K28Z013.datum540.root
  root2 := Elkies28.K28Z013.datum541.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60956, by decide⟩ ⟨60957, by decide⟩ ⟨60958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143788) = [(60956, 2), (60957, 2), (60958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum539 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum540 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum541 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum539 (mem304 Elkies28.K28Z013.datum539 hm0) ⟨60956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum540 (mem304 Elkies28.K28Z013.datum540 hm1) ⟨60957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum541 (mem304 Elkies28.K28Z013.datum541 hm2) ⟨60958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143788

namespace Row143789
local instance : Fact (Nat.Prime 763141) := ⟨Elkies28.K28Z013.datum545.prime⟩
noncomputable def split : SplitData 763141 where
  t0 := Elkies28.K28Z013.datum545.translatedRoot
  t1 := Elkies28.K28Z013.datum546.translatedRoot
  t2 := Elkies28.K28Z013.datum547.translatedRoot
  exponent := Elkies28.K28Z013.datum545.exponent
  root0 := Elkies28.K28Z013.datum545.root
  root1 := Elkies28.K28Z013.datum546.root
  root2 := Elkies28.K28Z013.datum547.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60962, by decide⟩ ⟨60963, by decide⟩ ⟨60964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143789) = [(60962, 2), (60963, 2), (60964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum545 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum546 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum547 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum545 (mem304 Elkies28.K28Z013.datum545 hm0) ⟨60962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum546 (mem304 Elkies28.K28Z013.datum546 hm1) ⟨60963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum547 (mem304 Elkies28.K28Z013.datum547 hm2) ⟨60964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143789

namespace Row143790
local instance : Fact (Nat.Prime 763159) := ⟨Elkies28.K28Z013.datum549.prime⟩
noncomputable def split : SplitData 763159 where
  t0 := Elkies28.K28Z013.datum549.translatedRoot
  t1 := Elkies28.K28Z013.datum550.translatedRoot
  t2 := Elkies28.K28Z013.datum551.translatedRoot
  exponent := Elkies28.K28Z013.datum549.exponent
  root0 := Elkies28.K28Z013.datum549.root
  root1 := Elkies28.K28Z013.datum550.root
  root2 := Elkies28.K28Z013.datum551.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60966, by decide⟩ ⟨60967, by decide⟩ ⟨60968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143790) = [(60966, 2), (60967, 2), (60968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum549 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum550 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum551 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum549 (mem304 Elkies28.K28Z013.datum549 hm0) ⟨60966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum550 (mem304 Elkies28.K28Z013.datum550 hm1) ⟨60967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum551 (mem304 Elkies28.K28Z013.datum551 hm2) ⟨60968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143790

namespace Row143791
local instance : Fact (Nat.Prime 763183) := ⟨Elkies28.K28Z013.datum552.prime⟩
noncomputable def split : SplitData 763183 where
  t0 := Elkies28.K28Z013.datum552.translatedRoot
  t1 := Elkies28.K28Z013.datum553.translatedRoot
  t2 := Elkies28.K28Z013.datum554.translatedRoot
  exponent := Elkies28.K28Z013.datum552.exponent
  root0 := Elkies28.K28Z013.datum552.root
  root1 := Elkies28.K28Z013.datum553.root
  root2 := Elkies28.K28Z013.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60969, by decide⟩ ⟨60970, by decide⟩ ⟨60971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143791) = [(60969, 2), (60970, 2), (60971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum552 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum553 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum554 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum552 (mem304 Elkies28.K28Z013.datum552 hm0) ⟨60969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum553 (mem304 Elkies28.K28Z013.datum553 hm1) ⟨60970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum554 (mem304 Elkies28.K28Z013.datum554 hm2) ⟨60971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143791

namespace Row143792
local instance : Fact (Nat.Prime 763223) := ⟨Elkies28.K28Z013.datum555.prime⟩
noncomputable def split : SplitData 763223 where
  t0 := Elkies28.K28Z013.datum555.translatedRoot
  t1 := Elkies28.K28Z013.datum556.translatedRoot
  t2 := Elkies28.K28Z013.datum557.translatedRoot
  exponent := Elkies28.K28Z013.datum555.exponent
  root0 := Elkies28.K28Z013.datum555.root
  root1 := Elkies28.K28Z013.datum556.root
  root2 := Elkies28.K28Z013.datum557.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60972, by decide⟩ ⟨60973, by decide⟩ ⟨60974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143792) = [(60972, 2), (60973, 2), (60974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum555 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum556 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum557 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum555 (mem304 Elkies28.K28Z013.datum555 hm0) ⟨60972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum556 (mem304 Elkies28.K28Z013.datum556 hm1) ⟨60973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum557 (mem304 Elkies28.K28Z013.datum557 hm2) ⟨60974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143792

namespace Row143793
local instance : Fact (Nat.Prime 763339) := ⟨Elkies28.K28Z013.datum562.prime⟩
noncomputable def split : SplitData 763339 where
  t0 := Elkies28.K28Z013.datum562.translatedRoot
  t1 := Elkies28.K28Z013.datum563.translatedRoot
  t2 := Elkies28.K28Z013.datum564.translatedRoot
  exponent := Elkies28.K28Z013.datum562.exponent
  root0 := Elkies28.K28Z013.datum562.root
  root1 := Elkies28.K28Z013.datum563.root
  root2 := Elkies28.K28Z013.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60979, by decide⟩ ⟨60980, by decide⟩ ⟨60981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143793) = [(60979, 2), (60980, 2), (60981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum562 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum563 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum564 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum562 (mem304 Elkies28.K28Z013.datum562 hm0) ⟨60979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum563 (mem304 Elkies28.K28Z013.datum563 hm1) ⟨60980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum564 (mem304 Elkies28.K28Z013.datum564 hm2) ⟨60981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143793

namespace Row143794
local instance : Fact (Nat.Prime 763349) := ⟨Elkies28.K28Z013.datum565.prime⟩
noncomputable def split : SplitData 763349 where
  t0 := Elkies28.K28Z013.datum565.translatedRoot
  t1 := Elkies28.K28Z013.datum566.translatedRoot
  t2 := Elkies28.K28Z013.datum567.translatedRoot
  exponent := Elkies28.K28Z013.datum565.exponent
  root0 := Elkies28.K28Z013.datum565.root
  root1 := Elkies28.K28Z013.datum566.root
  root2 := Elkies28.K28Z013.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60982, by decide⟩ ⟨60983, by decide⟩ ⟨60984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143794) = [(60982, 2), (60983, 2), (60984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum565 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum566 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum567 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum565 (mem304 Elkies28.K28Z013.datum565 hm0) ⟨60982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum566 (mem304 Elkies28.K28Z013.datum566 hm1) ⟨60983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum567 (mem304 Elkies28.K28Z013.datum567 hm2) ⟨60984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143794

namespace Row143795
local instance : Fact (Nat.Prime 763369) := ⟨Elkies28.K28Z013.datum568.prime⟩
noncomputable def split : SplitData 763369 where
  t0 := Elkies28.K28Z013.datum568.translatedRoot
  t1 := Elkies28.K28Z013.datum569.translatedRoot
  t2 := Elkies28.K28Z013.datum570.translatedRoot
  exponent := Elkies28.K28Z013.datum568.exponent
  root0 := Elkies28.K28Z013.datum568.root
  root1 := Elkies28.K28Z013.datum569.root
  root2 := Elkies28.K28Z013.datum570.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60985, by decide⟩ ⟨60986, by decide⟩ ⟨60987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143795) = [(60985, 2), (60986, 2), (60987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum568 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum569 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum570 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum568 (mem304 Elkies28.K28Z013.datum568 hm0) ⟨60985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum569 (mem304 Elkies28.K28Z013.datum569 hm1) ⟨60986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum570 (mem304 Elkies28.K28Z013.datum570 hm2) ⟨60987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143795

namespace Row143796
local instance : Fact (Nat.Prime 763381) := ⟨Elkies28.K28Z013.datum571.prime⟩
noncomputable def split : SplitData 763381 where
  t0 := Elkies28.K28Z013.datum571.translatedRoot
  t1 := Elkies28.K28Z013.datum572.translatedRoot
  t2 := Elkies28.K28Z013.datum573.translatedRoot
  exponent := Elkies28.K28Z013.datum571.exponent
  root0 := Elkies28.K28Z013.datum571.root
  root1 := Elkies28.K28Z013.datum572.root
  root2 := Elkies28.K28Z013.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60988, by decide⟩ ⟨60989, by decide⟩ ⟨60990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143796) = [(60988, 2), (60989, 2), (60990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum571 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum572 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum573 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum571 (mem304 Elkies28.K28Z013.datum571 hm0) ⟨60988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum572 (mem304 Elkies28.K28Z013.datum572 hm1) ⟨60989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum573 (mem304 Elkies28.K28Z013.datum573 hm2) ⟨60990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143796

namespace Row143797
local instance : Fact (Nat.Prime 763493) := ⟨Elkies28.K28Z013.datum578.prime⟩
noncomputable def split : SplitData 763493 where
  t0 := Elkies28.K28Z013.datum578.translatedRoot
  t1 := Elkies28.K28Z013.datum579.translatedRoot
  t2 := Elkies28.K28Z013.datum580.translatedRoot
  exponent := Elkies28.K28Z013.datum578.exponent
  root0 := Elkies28.K28Z013.datum578.root
  root1 := Elkies28.K28Z013.datum579.root
  root2 := Elkies28.K28Z013.datum580.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨60995, by decide⟩ ⟨60996, by decide⟩ ⟨60997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143797) = [(60995, 2), (60996, 2), (60997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum578 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum579 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum580 ∈ Elkies28.K28C304.rawData := by simp [Elkies28.K28C304.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum578 (mem304 Elkies28.K28Z013.datum578 hm0) ⟨60995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum579 (mem304 Elkies28.K28Z013.datum579 hm1) ⟨60996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum580 (mem304 Elkies28.K28Z013.datum580 hm2) ⟨60997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143797

namespace Row143798
local instance : Fact (Nat.Prime 763649) := ⟨Elkies28.K28Z013.datum584.prime⟩
noncomputable def split : SplitData 763649 where
  t0 := Elkies28.K28Z013.datum584.translatedRoot
  t1 := Elkies28.K28Z013.datum585.translatedRoot
  t2 := Elkies28.K28Z013.datum586.translatedRoot
  exponent := Elkies28.K28Z013.datum584.exponent
  root0 := Elkies28.K28Z013.datum584.root
  root1 := Elkies28.K28Z013.datum585.root
  root2 := Elkies28.K28Z013.datum586.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61001, by decide⟩ ⟨61002, by decide⟩ ⟨61003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143798) = [(61001, 2), (61002, 2), (61003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum584 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum585 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum586 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum584 (mem305 Elkies28.K28Z013.datum584 hm0) ⟨61001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum585 (mem305 Elkies28.K28Z013.datum585 hm1) ⟨61002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum586 (mem305 Elkies28.K28Z013.datum586 hm2) ⟨61003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143798

namespace Row143799
local instance : Fact (Nat.Prime 763673) := ⟨Elkies28.K28Z013.datum587.prime⟩
noncomputable def split : SplitData 763673 where
  t0 := Elkies28.K28Z013.datum587.translatedRoot
  t1 := Elkies28.K28Z013.datum588.translatedRoot
  t2 := Elkies28.K28Z013.datum589.translatedRoot
  exponent := Elkies28.K28Z013.datum587.exponent
  root0 := Elkies28.K28Z013.datum587.root
  root1 := Elkies28.K28Z013.datum588.root
  root2 := Elkies28.K28Z013.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61004, by decide⟩ ⟨61005, by decide⟩ ⟨61006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143799) = [(61004, 2), (61005, 2), (61006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum587 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum588 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum589 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum587 (mem305 Elkies28.K28Z013.datum587 hm0) ⟨61004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum588 (mem305 Elkies28.K28Z013.datum588 hm1) ⟨61005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum589 (mem305 Elkies28.K28Z013.datum589 hm2) ⟨61006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143799

namespace Row143800
local instance : Fact (Nat.Prime 763811) := ⟨Elkies28.K28Z013.datum593.prime⟩
noncomputable def split : SplitData 763811 where
  t0 := Elkies28.K28Z013.datum593.translatedRoot
  t1 := Elkies28.K28Z013.datum594.translatedRoot
  t2 := Elkies28.K28Z013.datum595.translatedRoot
  exponent := Elkies28.K28Z013.datum593.exponent
  root0 := Elkies28.K28Z013.datum593.root
  root1 := Elkies28.K28Z013.datum594.root
  root2 := Elkies28.K28Z013.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61010, by decide⟩ ⟨61011, by decide⟩ ⟨61012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143800) = [(61010, 2), (61011, 2), (61012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum593 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum594 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum595 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum593 (mem305 Elkies28.K28Z013.datum593 hm0) ⟨61010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum594 (mem305 Elkies28.K28Z013.datum594 hm1) ⟨61011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum595 (mem305 Elkies28.K28Z013.datum595 hm2) ⟨61012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143800

namespace Row143801
local instance : Fact (Nat.Prime 763921) := ⟨Elkies28.K28Z013.datum602.prime⟩
noncomputable def split : SplitData 763921 where
  t0 := Elkies28.K28Z013.datum602.translatedRoot
  t1 := Elkies28.K28Z013.datum603.translatedRoot
  t2 := Elkies28.K28Z013.datum604.translatedRoot
  exponent := Elkies28.K28Z013.datum602.exponent
  root0 := Elkies28.K28Z013.datum602.root
  root1 := Elkies28.K28Z013.datum603.root
  root2 := Elkies28.K28Z013.datum604.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61019, by decide⟩ ⟨61020, by decide⟩ ⟨61021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143801) = [(61019, 2), (61020, 2), (61021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum602 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum603 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum604 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum602 (mem305 Elkies28.K28Z013.datum602 hm0) ⟨61019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum603 (mem305 Elkies28.K28Z013.datum603 hm1) ⟨61020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum604 (mem305 Elkies28.K28Z013.datum604 hm2) ⟨61021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143801

namespace Row143802
local instance : Fact (Nat.Prime 763957) := ⟨Elkies28.K28Z013.datum608.prime⟩
noncomputable def split : SplitData 763957 where
  t0 := Elkies28.K28Z013.datum608.translatedRoot
  t1 := Elkies28.K28Z013.datum609.translatedRoot
  t2 := Elkies28.K28Z013.datum610.translatedRoot
  exponent := Elkies28.K28Z013.datum608.exponent
  root0 := Elkies28.K28Z013.datum608.root
  root1 := Elkies28.K28Z013.datum609.root
  root2 := Elkies28.K28Z013.datum610.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61025, by decide⟩ ⟨61026, by decide⟩ ⟨61027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143802) = [(61025, 2), (61026, 2), (61027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum608 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum609 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum610 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum608 (mem305 Elkies28.K28Z013.datum608 hm0) ⟨61025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum609 (mem305 Elkies28.K28Z013.datum609 hm1) ⟨61026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum610 (mem305 Elkies28.K28Z013.datum610 hm2) ⟨61027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143802

namespace Row143803
local instance : Fact (Nat.Prime 764051) := ⟨Elkies28.K28Z013.datum617.prime⟩
noncomputable def split : SplitData 764051 where
  t0 := Elkies28.K28Z013.datum617.translatedRoot
  t1 := Elkies28.K28Z013.datum618.translatedRoot
  t2 := Elkies28.K28Z013.datum619.translatedRoot
  exponent := Elkies28.K28Z013.datum617.exponent
  root0 := Elkies28.K28Z013.datum617.root
  root1 := Elkies28.K28Z013.datum618.root
  root2 := Elkies28.K28Z013.datum619.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61034, by decide⟩ ⟨61035, by decide⟩ ⟨61036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143803) = [(61034, 2), (61035, 2), (61036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum617 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum618 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum619 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum617 (mem305 Elkies28.K28Z013.datum617 hm0) ⟨61034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum618 (mem305 Elkies28.K28Z013.datum618 hm1) ⟨61035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum619 (mem305 Elkies28.K28Z013.datum619 hm2) ⟨61036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143803

namespace Row143804
local instance : Fact (Nat.Prime 764059) := ⟨Elkies28.K28Z013.datum620.prime⟩
noncomputable def split : SplitData 764059 where
  t0 := Elkies28.K28Z013.datum620.translatedRoot
  t1 := Elkies28.K28Z013.datum621.translatedRoot
  t2 := Elkies28.K28Z013.datum622.translatedRoot
  exponent := Elkies28.K28Z013.datum620.exponent
  root0 := Elkies28.K28Z013.datum620.root
  root1 := Elkies28.K28Z013.datum621.root
  root2 := Elkies28.K28Z013.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61037, by decide⟩ ⟨61038, by decide⟩ ⟨61039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143804) = [(61037, 2), (61038, 2), (61039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum620 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum621 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum622 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum620 (mem305 Elkies28.K28Z013.datum620 hm0) ⟨61037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum621 (mem305 Elkies28.K28Z013.datum621 hm1) ⟨61038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum622 (mem305 Elkies28.K28Z013.datum622 hm2) ⟨61039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143804

namespace Row143805
local instance : Fact (Nat.Prime 764587) := ⟨Elkies28.K28Z013.datum642.prime⟩
noncomputable def split : SplitData 764587 where
  t0 := Elkies28.K28Z013.datum642.translatedRoot
  t1 := Elkies28.K28Z013.datum643.translatedRoot
  t2 := Elkies28.K28Z013.datum644.translatedRoot
  exponent := Elkies28.K28Z013.datum642.exponent
  root0 := Elkies28.K28Z013.datum642.root
  root1 := Elkies28.K28Z013.datum643.root
  root2 := Elkies28.K28Z013.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61059, by decide⟩ ⟨61060, by decide⟩ ⟨61061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143805) = [(61059, 2), (61060, 2), (61061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum642 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum643 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum644 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum642 (mem305 Elkies28.K28Z013.datum642 hm0) ⟨61059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum643 (mem305 Elkies28.K28Z013.datum643 hm1) ⟨61060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum644 (mem305 Elkies28.K28Z013.datum644 hm2) ⟨61061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143805

namespace Row143806
local instance : Fact (Nat.Prime 764789) := ⟨Elkies28.K28Z013.datum653.prime⟩
noncomputable def split : SplitData 764789 where
  t0 := Elkies28.K28Z013.datum653.translatedRoot
  t1 := Elkies28.K28Z013.datum654.translatedRoot
  t2 := Elkies28.K28Z013.datum655.translatedRoot
  exponent := Elkies28.K28Z013.datum653.exponent
  root0 := Elkies28.K28Z013.datum653.root
  root1 := Elkies28.K28Z013.datum654.root
  root2 := Elkies28.K28Z013.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61070, by decide⟩ ⟨61071, by decide⟩ ⟨61072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143806) = [(61070, 2), (61071, 2), (61072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum653 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum654 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum655 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum653 (mem305 Elkies28.K28Z013.datum653 hm0) ⟨61070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum654 (mem305 Elkies28.K28Z013.datum654 hm1) ⟨61071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum655 (mem305 Elkies28.K28Z013.datum655 hm2) ⟨61072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143806

namespace Row143807
local instance : Fact (Nat.Prime 765007) := ⟨Elkies28.K28Z013.datum665.prime⟩
noncomputable def split : SplitData 765007 where
  t0 := Elkies28.K28Z013.datum665.translatedRoot
  t1 := Elkies28.K28Z013.datum666.translatedRoot
  t2 := Elkies28.K28Z013.datum667.translatedRoot
  exponent := Elkies28.K28Z013.datum665.exponent
  root0 := Elkies28.K28Z013.datum665.root
  root1 := Elkies28.K28Z013.datum666.root
  root2 := Elkies28.K28Z013.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61082, by decide⟩ ⟨61083, by decide⟩ ⟨61084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143807) = [(61082, 2), (61083, 2), (61084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum665 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum666 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum667 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum665 (mem305 Elkies28.K28Z013.datum665 hm0) ⟨61082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum666 (mem305 Elkies28.K28Z013.datum666 hm1) ⟨61083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum667 (mem305 Elkies28.K28Z013.datum667 hm2) ⟨61084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143807

namespace Row143808
local instance : Fact (Nat.Prime 765031) := ⟨Elkies28.K28Z013.datum668.prime⟩
noncomputable def split : SplitData 765031 where
  t0 := Elkies28.K28Z013.datum668.translatedRoot
  t1 := Elkies28.K28Z013.datum669.translatedRoot
  t2 := Elkies28.K28Z013.datum670.translatedRoot
  exponent := Elkies28.K28Z013.datum668.exponent
  root0 := Elkies28.K28Z013.datum668.root
  root1 := Elkies28.K28Z013.datum669.root
  root2 := Elkies28.K28Z013.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61085, by decide⟩ ⟨61086, by decide⟩ ⟨61087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143808) = [(61085, 2), (61086, 2), (61087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum668 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum669 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum670 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum668 (mem305 Elkies28.K28Z013.datum668 hm0) ⟨61085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum669 (mem305 Elkies28.K28Z013.datum669 hm1) ⟨61086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum670 (mem305 Elkies28.K28Z013.datum670 hm2) ⟨61087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143808

namespace Row143809
local instance : Fact (Nat.Prime 765043) := ⟨Elkies28.K28Z013.datum672.prime⟩
noncomputable def split : SplitData 765043 where
  t0 := Elkies28.K28Z013.datum672.translatedRoot
  t1 := Elkies28.K28Z013.datum673.translatedRoot
  t2 := Elkies28.K28Z013.datum674.translatedRoot
  exponent := Elkies28.K28Z013.datum672.exponent
  root0 := Elkies28.K28Z013.datum672.root
  root1 := Elkies28.K28Z013.datum673.root
  root2 := Elkies28.K28Z013.datum674.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61089, by decide⟩ ⟨61090, by decide⟩ ⟨61091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143809) = [(61089, 2), (61090, 2), (61091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum672 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum673 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum674 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum672 (mem305 Elkies28.K28Z013.datum672 hm0) ⟨61089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum673 (mem305 Elkies28.K28Z013.datum673 hm1) ⟨61090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum674 (mem305 Elkies28.K28Z013.datum674 hm2) ⟨61091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143809

namespace Row143810
local instance : Fact (Nat.Prime 765059) := ⟨Elkies28.K28Z013.datum676.prime⟩
noncomputable def split : SplitData 765059 where
  t0 := Elkies28.K28Z013.datum676.translatedRoot
  t1 := Elkies28.K28Z013.datum677.translatedRoot
  t2 := Elkies28.K28Z013.datum678.translatedRoot
  exponent := Elkies28.K28Z013.datum676.exponent
  root0 := Elkies28.K28Z013.datum676.root
  root1 := Elkies28.K28Z013.datum677.root
  root2 := Elkies28.K28Z013.datum678.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61093, by decide⟩ ⟨61094, by decide⟩ ⟨61095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143810) = [(61093, 2), (61094, 2), (61095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum676 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum677 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum678 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum676 (mem305 Elkies28.K28Z013.datum676 hm0) ⟨61093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum677 (mem305 Elkies28.K28Z013.datum677 hm1) ⟨61094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum678 (mem305 Elkies28.K28Z013.datum678 hm2) ⟨61095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143810

namespace Row143811
local instance : Fact (Nat.Prime 765109) := ⟨Elkies28.K28Z013.datum681.prime⟩
noncomputable def split : SplitData 765109 where
  t0 := Elkies28.K28Z013.datum681.translatedRoot
  t1 := Elkies28.K28Z013.datum682.translatedRoot
  t2 := Elkies28.K28Z013.datum683.translatedRoot
  exponent := Elkies28.K28Z013.datum681.exponent
  root0 := Elkies28.K28Z013.datum681.root
  root1 := Elkies28.K28Z013.datum682.root
  root2 := Elkies28.K28Z013.datum683.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61098, by decide⟩ ⟨61099, by decide⟩ ⟨61100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143811) = [(61098, 2), (61099, 2), (61100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum681 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum682 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum683 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum681 (mem305 Elkies28.K28Z013.datum681 hm0) ⟨61098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum682 (mem305 Elkies28.K28Z013.datum682 hm1) ⟨61099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum683 (mem305 Elkies28.K28Z013.datum683 hm2) ⟨61100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143811

namespace Row143812
local instance : Fact (Nat.Prime 765131) := ⟨Elkies28.K28Z013.datum684.prime⟩
noncomputable def split : SplitData 765131 where
  t0 := Elkies28.K28Z013.datum684.translatedRoot
  t1 := Elkies28.K28Z013.datum685.translatedRoot
  t2 := Elkies28.K28Z013.datum686.translatedRoot
  exponent := Elkies28.K28Z013.datum684.exponent
  root0 := Elkies28.K28Z013.datum684.root
  root1 := Elkies28.K28Z013.datum685.root
  root2 := Elkies28.K28Z013.datum686.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61101, by decide⟩ ⟨61102, by decide⟩ ⟨61103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143812) = [(61101, 2), (61102, 2), (61103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum684 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum685 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum686 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum684 (mem305 Elkies28.K28Z013.datum684 hm0) ⟨61101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum685 (mem305 Elkies28.K28Z013.datum685 hm1) ⟨61102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum686 (mem305 Elkies28.K28Z013.datum686 hm2) ⟨61103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143812

namespace Row143813
local instance : Fact (Nat.Prime 765143) := ⟨Elkies28.K28Z013.datum689.prime⟩
noncomputable def split : SplitData 765143 where
  t0 := Elkies28.K28Z013.datum689.translatedRoot
  t1 := Elkies28.K28Z013.datum690.translatedRoot
  t2 := Elkies28.K28Z013.datum691.translatedRoot
  exponent := Elkies28.K28Z013.datum689.exponent
  root0 := Elkies28.K28Z013.datum689.root
  root1 := Elkies28.K28Z013.datum690.root
  root2 := Elkies28.K28Z013.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61106, by decide⟩ ⟨61107, by decide⟩ ⟨61108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143813) = [(61106, 2), (61107, 2), (61108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum689 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum690 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum691 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum689 (mem305 Elkies28.K28Z013.datum689 hm0) ⟨61106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum690 (mem305 Elkies28.K28Z013.datum690 hm1) ⟨61107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum691 (mem305 Elkies28.K28Z013.datum691 hm2) ⟨61108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143813

namespace Row143814
local instance : Fact (Nat.Prime 765307) := ⟨Elkies28.K28Z013.datum703.prime⟩
noncomputable def split : SplitData 765307 where
  t0 := Elkies28.K28Z013.datum703.translatedRoot
  t1 := Elkies28.K28Z013.datum704.translatedRoot
  t2 := Elkies28.K28Z013.datum705.translatedRoot
  exponent := Elkies28.K28Z013.datum703.exponent
  root0 := Elkies28.K28Z013.datum703.root
  root1 := Elkies28.K28Z013.datum704.root
  root2 := Elkies28.K28Z013.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61120, by decide⟩ ⟨61121, by decide⟩ ⟨61122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143814) = [(61120, 2), (61121, 2), (61122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum703 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum704 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum705 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum703 (mem305 Elkies28.K28Z013.datum703 hm0) ⟨61120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum704 (mem305 Elkies28.K28Z013.datum704 hm1) ⟨61121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum705 (mem305 Elkies28.K28Z013.datum705 hm2) ⟨61122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143814

namespace Row143815
local instance : Fact (Nat.Prime 765313) := ⟨Elkies28.K28Z013.datum706.prime⟩
noncomputable def split : SplitData 765313 where
  t0 := Elkies28.K28Z013.datum706.translatedRoot
  t1 := Elkies28.K28Z013.datum707.translatedRoot
  t2 := Elkies28.K28Z013.datum708.translatedRoot
  exponent := Elkies28.K28Z013.datum706.exponent
  root0 := Elkies28.K28Z013.datum706.root
  root1 := Elkies28.K28Z013.datum707.root
  root2 := Elkies28.K28Z013.datum708.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61123, by decide⟩ ⟨61124, by decide⟩ ⟨61125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143815) = [(61123, 2), (61124, 2), (61125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum706 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum707 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum708 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum706 (mem305 Elkies28.K28Z013.datum706 hm0) ⟨61123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum707 (mem305 Elkies28.K28Z013.datum707 hm1) ⟨61124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum708 (mem305 Elkies28.K28Z013.datum708 hm2) ⟨61125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143815

namespace Row143816
local instance : Fact (Nat.Prime 765487) := ⟨Elkies28.K28Z013.datum716.prime⟩
noncomputable def split : SplitData 765487 where
  t0 := Elkies28.K28Z013.datum716.translatedRoot
  t1 := Elkies28.K28Z013.datum717.translatedRoot
  t2 := Elkies28.K28Z013.datum718.translatedRoot
  exponent := Elkies28.K28Z013.datum716.exponent
  root0 := Elkies28.K28Z013.datum716.root
  root1 := Elkies28.K28Z013.datum717.root
  root2 := Elkies28.K28Z013.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61133, by decide⟩ ⟨61134, by decide⟩ ⟨61135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143816) = [(61133, 2), (61134, 2), (61135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum716 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum717 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum718 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum716 (mem305 Elkies28.K28Z013.datum716 hm0) ⟨61133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum717 (mem305 Elkies28.K28Z013.datum717 hm1) ⟨61134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum718 (mem305 Elkies28.K28Z013.datum718 hm2) ⟨61135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143816

namespace Row143817
local instance : Fact (Nat.Prime 765851) := ⟨Elkies28.K28Z013.datum734.prime⟩
noncomputable def split : SplitData 765851 where
  t0 := Elkies28.K28Z013.datum734.translatedRoot
  t1 := Elkies28.K28Z013.datum735.translatedRoot
  t2 := Elkies28.K28Z013.datum736.translatedRoot
  exponent := Elkies28.K28Z013.datum734.exponent
  root0 := Elkies28.K28Z013.datum734.root
  root1 := Elkies28.K28Z013.datum735.root
  root2 := Elkies28.K28Z013.datum736.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61151, by decide⟩ ⟨61152, by decide⟩ ⟨61153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143817) = [(61151, 2), (61152, 2), (61153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum734 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum735 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum736 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum734 (mem305 Elkies28.K28Z013.datum734 hm0) ⟨61151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum735 (mem305 Elkies28.K28Z013.datum735 hm1) ⟨61152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum736 (mem305 Elkies28.K28Z013.datum736 hm2) ⟨61153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143817

namespace Row143818
local instance : Fact (Nat.Prime 765859) := ⟨Elkies28.K28Z013.datum738.prime⟩
noncomputable def split : SplitData 765859 where
  t0 := Elkies28.K28Z013.datum738.translatedRoot
  t1 := Elkies28.K28Z013.datum739.translatedRoot
  t2 := Elkies28.K28Z013.datum740.translatedRoot
  exponent := Elkies28.K28Z013.datum738.exponent
  root0 := Elkies28.K28Z013.datum738.root
  root1 := Elkies28.K28Z013.datum739.root
  root2 := Elkies28.K28Z013.datum740.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61155, by decide⟩ ⟨61156, by decide⟩ ⟨61157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143818) = [(61155, 2), (61156, 2), (61157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum738 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum739 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum740 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum738 (mem305 Elkies28.K28Z013.datum738 hm0) ⟨61155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum739 (mem305 Elkies28.K28Z013.datum739 hm1) ⟨61156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum740 (mem305 Elkies28.K28Z013.datum740 hm2) ⟨61157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143818

namespace Row143819
local instance : Fact (Nat.Prime 765949) := ⟨Elkies28.K28Z013.datum746.prime⟩
noncomputable def split : SplitData 765949 where
  t0 := Elkies28.K28Z013.datum746.translatedRoot
  t1 := Elkies28.K28Z013.datum747.translatedRoot
  t2 := Elkies28.K28Z013.datum748.translatedRoot
  exponent := Elkies28.K28Z013.datum746.exponent
  root0 := Elkies28.K28Z013.datum746.root
  root1 := Elkies28.K28Z013.datum747.root
  root2 := Elkies28.K28Z013.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61163, by decide⟩ ⟨61164, by decide⟩ ⟨61165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143819) = [(61163, 2), (61164, 2), (61165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum746 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum747 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum748 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum746 (mem305 Elkies28.K28Z013.datum746 hm0) ⟨61163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum747 (mem305 Elkies28.K28Z013.datum747 hm1) ⟨61164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum748 (mem305 Elkies28.K28Z013.datum748 hm2) ⟨61165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143819

namespace Row143820
local instance : Fact (Nat.Prime 766021) := ⟨Elkies28.K28Z013.datum751.prime⟩
noncomputable def split : SplitData 766021 where
  t0 := Elkies28.K28Z013.datum751.translatedRoot
  t1 := Elkies28.K28Z013.datum752.translatedRoot
  t2 := Elkies28.K28Z013.datum753.translatedRoot
  exponent := Elkies28.K28Z013.datum751.exponent
  root0 := Elkies28.K28Z013.datum751.root
  root1 := Elkies28.K28Z013.datum752.root
  root2 := Elkies28.K28Z013.datum753.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61168, by decide⟩ ⟨61169, by decide⟩ ⟨61170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143820) = [(61168, 2), (61169, 2), (61170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum751 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum752 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum753 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum751 (mem305 Elkies28.K28Z013.datum751 hm0) ⟨61168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum752 (mem305 Elkies28.K28Z013.datum752 hm1) ⟨61169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum753 (mem305 Elkies28.K28Z013.datum753 hm2) ⟨61170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143820

namespace Row143821
local instance : Fact (Nat.Prime 766301) := ⟨Elkies28.K28Z013.datum767.prime⟩
noncomputable def split : SplitData 766301 where
  t0 := Elkies28.K28Z013.datum767.translatedRoot
  t1 := Elkies28.K28Z013.datum768.translatedRoot
  t2 := Elkies28.K28Z013.datum769.translatedRoot
  exponent := Elkies28.K28Z013.datum767.exponent
  root0 := Elkies28.K28Z013.datum767.root
  root1 := Elkies28.K28Z013.datum768.root
  root2 := Elkies28.K28Z013.datum769.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61184, by decide⟩ ⟨61185, by decide⟩ ⟨61186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143821) = [(61184, 2), (61185, 2), (61186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum767 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum768 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum769 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum767 (mem305 Elkies28.K28Z013.datum767 hm0) ⟨61184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum768 (mem305 Elkies28.K28Z013.datum768 hm1) ⟨61185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum769 (mem305 Elkies28.K28Z013.datum769 hm2) ⟨61186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143821

namespace Row143822
local instance : Fact (Nat.Prime 766373) := ⟨Elkies28.K28Z013.datum773.prime⟩
noncomputable def split : SplitData 766373 where
  t0 := Elkies28.K28Z013.datum773.translatedRoot
  t1 := Elkies28.K28Z013.datum774.translatedRoot
  t2 := Elkies28.K28Z013.datum775.translatedRoot
  exponent := Elkies28.K28Z013.datum773.exponent
  root0 := Elkies28.K28Z013.datum773.root
  root1 := Elkies28.K28Z013.datum774.root
  root2 := Elkies28.K28Z013.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61190, by decide⟩ ⟨61191, by decide⟩ ⟨61192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143822) = [(61190, 2), (61191, 2), (61192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum773 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum774 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum775 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum773 (mem305 Elkies28.K28Z013.datum773 hm0) ⟨61190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum774 (mem305 Elkies28.K28Z013.datum774 hm1) ⟨61191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum775 (mem305 Elkies28.K28Z013.datum775 hm2) ⟨61192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143822

namespace Row143823
local instance : Fact (Nat.Prime 766387) := ⟨Elkies28.K28Z013.datum776.prime⟩
noncomputable def split : SplitData 766387 where
  t0 := Elkies28.K28Z013.datum776.translatedRoot
  t1 := Elkies28.K28Z013.datum777.translatedRoot
  t2 := Elkies28.K28Z013.datum778.translatedRoot
  exponent := Elkies28.K28Z013.datum776.exponent
  root0 := Elkies28.K28Z013.datum776.root
  root1 := Elkies28.K28Z013.datum777.root
  root2 := Elkies28.K28Z013.datum778.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61193, by decide⟩ ⟨61194, by decide⟩ ⟨61195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143823) = [(61193, 2), (61194, 2), (61195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum776 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum777 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum778 ∈ Elkies28.K28C305.rawData := by simp [Elkies28.K28C305.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum776 (mem305 Elkies28.K28Z013.datum776 hm0) ⟨61193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum777 (mem305 Elkies28.K28Z013.datum777 hm1) ⟨61194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum778 (mem305 Elkies28.K28Z013.datum778 hm2) ⟨61195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143823

namespace Row143824
local instance : Fact (Nat.Prime 766679) := ⟨Elkies28.K28Z013.datum790.prime⟩
noncomputable def split : SplitData 766679 where
  t0 := Elkies28.K28Z013.datum790.translatedRoot
  t1 := Elkies28.K28Z013.datum791.translatedRoot
  t2 := Elkies28.K28Z013.datum792.translatedRoot
  exponent := Elkies28.K28Z013.datum790.exponent
  root0 := Elkies28.K28Z013.datum790.root
  root1 := Elkies28.K28Z013.datum791.root
  root2 := Elkies28.K28Z013.datum792.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61207, by decide⟩ ⟨61208, by decide⟩ ⟨61209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143824) = [(61207, 2), (61208, 2), (61209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum790 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum791 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum792 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum790 (mem306 Elkies28.K28Z013.datum790 hm0) ⟨61207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum791 (mem306 Elkies28.K28Z013.datum791 hm1) ⟨61208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum792 (mem306 Elkies28.K28Z013.datum792 hm2) ⟨61209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143824

namespace Row143825
local instance : Fact (Nat.Prime 766721) := ⟨Elkies28.K28Z013.datum793.prime⟩
noncomputable def split : SplitData 766721 where
  t0 := Elkies28.K28Z013.datum793.translatedRoot
  t1 := Elkies28.K28Z013.datum794.translatedRoot
  t2 := Elkies28.K28Z013.datum795.translatedRoot
  exponent := Elkies28.K28Z013.datum793.exponent
  root0 := Elkies28.K28Z013.datum793.root
  root1 := Elkies28.K28Z013.datum794.root
  root2 := Elkies28.K28Z013.datum795.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61210, by decide⟩ ⟨61211, by decide⟩ ⟨61212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143825) = [(61210, 2), (61211, 2), (61212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum793 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum794 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum795 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum793 (mem306 Elkies28.K28Z013.datum793 hm0) ⟨61210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum794 (mem306 Elkies28.K28Z013.datum794 hm1) ⟨61211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum795 (mem306 Elkies28.K28Z013.datum795 hm2) ⟨61212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143825

namespace Row143826
local instance : Fact (Nat.Prime 766769) := ⟨Elkies28.K28Z013.datum797.prime⟩
noncomputable def split : SplitData 766769 where
  t0 := Elkies28.K28Z013.datum797.translatedRoot
  t1 := Elkies28.K28Z013.datum798.translatedRoot
  t2 := Elkies28.K28Z013.datum799.translatedRoot
  exponent := Elkies28.K28Z013.datum797.exponent
  root0 := Elkies28.K28Z013.datum797.root
  root1 := Elkies28.K28Z013.datum798.root
  root2 := Elkies28.K28Z013.datum799.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61214, by decide⟩ ⟨61215, by decide⟩ ⟨61216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143826) = [(61214, 2), (61215, 2), (61216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum797 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum798 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum799 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum797 (mem306 Elkies28.K28Z013.datum797 hm0) ⟨61214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum798 (mem306 Elkies28.K28Z013.datum798 hm1) ⟨61215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum799 (mem306 Elkies28.K28Z013.datum799 hm2) ⟨61216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143826

namespace Row143827
local instance : Fact (Nat.Prime 766861) := ⟨Elkies28.K28Z013.datum802.prime⟩
noncomputable def split : SplitData 766861 where
  t0 := Elkies28.K28Z013.datum802.translatedRoot
  t1 := Elkies28.K28Z013.datum803.translatedRoot
  t2 := Elkies28.K28Z013.datum804.translatedRoot
  exponent := Elkies28.K28Z013.datum802.exponent
  root0 := Elkies28.K28Z013.datum802.root
  root1 := Elkies28.K28Z013.datum803.root
  root2 := Elkies28.K28Z013.datum804.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61219, by decide⟩ ⟨61220, by decide⟩ ⟨61221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143827) = [(61219, 2), (61220, 2), (61221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum802 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum803 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum804 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum802 (mem306 Elkies28.K28Z013.datum802 hm0) ⟨61219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum803 (mem306 Elkies28.K28Z013.datum803 hm1) ⟨61220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum804 (mem306 Elkies28.K28Z013.datum804 hm2) ⟨61221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143827

namespace Row143828
local instance : Fact (Nat.Prime 766873) := ⟨Elkies28.K28Z013.datum806.prime⟩
noncomputable def split : SplitData 766873 where
  t0 := Elkies28.K28Z013.datum806.translatedRoot
  t1 := Elkies28.K28Z013.datum807.translatedRoot
  t2 := Elkies28.K28Z013.datum808.translatedRoot
  exponent := Elkies28.K28Z013.datum806.exponent
  root0 := Elkies28.K28Z013.datum806.root
  root1 := Elkies28.K28Z013.datum807.root
  root2 := Elkies28.K28Z013.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61223, by decide⟩ ⟨61224, by decide⟩ ⟨61225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143828) = [(61223, 2), (61224, 2), (61225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum806 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum807 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum808 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum806 (mem306 Elkies28.K28Z013.datum806 hm0) ⟨61223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum807 (mem306 Elkies28.K28Z013.datum807 hm1) ⟨61224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum808 (mem306 Elkies28.K28Z013.datum808 hm2) ⟨61225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143828

namespace Row143829
local instance : Fact (Nat.Prime 767017) := ⟨Elkies28.K28Z013.datum813.prime⟩
noncomputable def split : SplitData 767017 where
  t0 := Elkies28.K28Z013.datum813.translatedRoot
  t1 := Elkies28.K28Z013.datum814.translatedRoot
  t2 := Elkies28.K28Z013.datum815.translatedRoot
  exponent := Elkies28.K28Z013.datum813.exponent
  root0 := Elkies28.K28Z013.datum813.root
  root1 := Elkies28.K28Z013.datum814.root
  root2 := Elkies28.K28Z013.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61230, by decide⟩ ⟨61231, by decide⟩ ⟨61232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143829) = [(61230, 2), (61231, 2), (61232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum813 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum814 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum815 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum813 (mem306 Elkies28.K28Z013.datum813 hm0) ⟨61230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum814 (mem306 Elkies28.K28Z013.datum814 hm1) ⟨61231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum815 (mem306 Elkies28.K28Z013.datum815 hm2) ⟨61232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143829

namespace Row143830
local instance : Fact (Nat.Prime 767051) := ⟨Elkies28.K28Z013.datum816.prime⟩
noncomputable def split : SplitData 767051 where
  t0 := Elkies28.K28Z013.datum816.translatedRoot
  t1 := Elkies28.K28Z013.datum817.translatedRoot
  t2 := Elkies28.K28Z013.datum818.translatedRoot
  exponent := Elkies28.K28Z013.datum816.exponent
  root0 := Elkies28.K28Z013.datum816.root
  root1 := Elkies28.K28Z013.datum817.root
  root2 := Elkies28.K28Z013.datum818.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61233, by decide⟩ ⟨61234, by decide⟩ ⟨61235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143830) = [(61233, 2), (61234, 2), (61235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum816 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum817 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum818 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum816 (mem306 Elkies28.K28Z013.datum816 hm0) ⟨61233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum817 (mem306 Elkies28.K28Z013.datum817 hm1) ⟨61234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum818 (mem306 Elkies28.K28Z013.datum818 hm2) ⟨61235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143830

namespace Row143831
local instance : Fact (Nat.Prime 767093) := ⟨Elkies28.K28Z013.datum821.prime⟩
noncomputable def split : SplitData 767093 where
  t0 := Elkies28.K28Z013.datum821.translatedRoot
  t1 := Elkies28.K28Z013.datum822.translatedRoot
  t2 := Elkies28.K28Z013.datum823.translatedRoot
  exponent := Elkies28.K28Z013.datum821.exponent
  root0 := Elkies28.K28Z013.datum821.root
  root1 := Elkies28.K28Z013.datum822.root
  root2 := Elkies28.K28Z013.datum823.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61238, by decide⟩ ⟨61239, by decide⟩ ⟨61240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143831) = [(61238, 2), (61239, 2), (61240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum821 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum822 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum823 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum821 (mem306 Elkies28.K28Z013.datum821 hm0) ⟨61238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum822 (mem306 Elkies28.K28Z013.datum822 hm1) ⟨61239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum823 (mem306 Elkies28.K28Z013.datum823 hm2) ⟨61240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143831

namespace Row143832
local instance : Fact (Nat.Prime 767161) := ⟨Elkies28.K28Z013.datum828.prime⟩
noncomputable def split : SplitData 767161 where
  t0 := Elkies28.K28Z013.datum828.translatedRoot
  t1 := Elkies28.K28Z013.datum829.translatedRoot
  t2 := Elkies28.K28Z013.datum830.translatedRoot
  exponent := Elkies28.K28Z013.datum828.exponent
  root0 := Elkies28.K28Z013.datum828.root
  root1 := Elkies28.K28Z013.datum829.root
  root2 := Elkies28.K28Z013.datum830.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61245, by decide⟩ ⟨61246, by decide⟩ ⟨61247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143832) = [(61245, 2), (61246, 2), (61247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum828 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum829 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum830 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum828 (mem306 Elkies28.K28Z013.datum828 hm0) ⟨61245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum829 (mem306 Elkies28.K28Z013.datum829 hm1) ⟨61246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum830 (mem306 Elkies28.K28Z013.datum830 hm2) ⟨61247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143832

namespace Row143833
local instance : Fact (Nat.Prime 767357) := ⟨Elkies28.K28Z013.datum839.prime⟩
noncomputable def split : SplitData 767357 where
  t0 := Elkies28.K28Z013.datum839.translatedRoot
  t1 := Elkies28.K28Z013.datum840.translatedRoot
  t2 := Elkies28.K28Z013.datum841.translatedRoot
  exponent := Elkies28.K28Z013.datum839.exponent
  root0 := Elkies28.K28Z013.datum839.root
  root1 := Elkies28.K28Z013.datum840.root
  root2 := Elkies28.K28Z013.datum841.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61256, by decide⟩ ⟨61257, by decide⟩ ⟨61258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143833) = [(61256, 2), (61257, 2), (61258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum839 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum840 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum841 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum839 (mem306 Elkies28.K28Z013.datum839 hm0) ⟨61256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum840 (mem306 Elkies28.K28Z013.datum840 hm1) ⟨61257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum841 (mem306 Elkies28.K28Z013.datum841 hm2) ⟨61258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143833

namespace Row143834
local instance : Fact (Nat.Prime 767399) := ⟨Elkies28.K28Z013.datum844.prime⟩
noncomputable def split : SplitData 767399 where
  t0 := Elkies28.K28Z013.datum844.translatedRoot
  t1 := Elkies28.K28Z013.datum845.translatedRoot
  t2 := Elkies28.K28Z013.datum846.translatedRoot
  exponent := Elkies28.K28Z013.datum844.exponent
  root0 := Elkies28.K28Z013.datum844.root
  root1 := Elkies28.K28Z013.datum845.root
  root2 := Elkies28.K28Z013.datum846.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61261, by decide⟩ ⟨61262, by decide⟩ ⟨61263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143834) = [(61261, 2), (61262, 2), (61263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum844 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum845 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum846 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum844 (mem306 Elkies28.K28Z013.datum844 hm0) ⟨61261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum845 (mem306 Elkies28.K28Z013.datum845 hm1) ⟨61262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum846 (mem306 Elkies28.K28Z013.datum846 hm2) ⟨61263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143834

namespace Row143835
local instance : Fact (Nat.Prime 767423) := ⟨Elkies28.K28Z013.datum847.prime⟩
noncomputable def split : SplitData 767423 where
  t0 := Elkies28.K28Z013.datum847.translatedRoot
  t1 := Elkies28.K28Z013.datum848.translatedRoot
  t2 := Elkies28.K28Z013.datum849.translatedRoot
  exponent := Elkies28.K28Z013.datum847.exponent
  root0 := Elkies28.K28Z013.datum847.root
  root1 := Elkies28.K28Z013.datum848.root
  root2 := Elkies28.K28Z013.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61264, by decide⟩ ⟨61265, by decide⟩ ⟨61266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143835) = [(61264, 2), (61265, 2), (61266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum847 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum848 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum849 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum847 (mem306 Elkies28.K28Z013.datum847 hm0) ⟨61264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum848 (mem306 Elkies28.K28Z013.datum848 hm1) ⟨61265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum849 (mem306 Elkies28.K28Z013.datum849 hm2) ⟨61266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143835

namespace Row143836
local instance : Fact (Nat.Prime 767471) := ⟨Elkies28.K28Z013.datum850.prime⟩
noncomputable def split : SplitData 767471 where
  t0 := Elkies28.K28Z013.datum850.translatedRoot
  t1 := Elkies28.K28Z013.datum851.translatedRoot
  t2 := Elkies28.K28Z013.datum852.translatedRoot
  exponent := Elkies28.K28Z013.datum850.exponent
  root0 := Elkies28.K28Z013.datum850.root
  root1 := Elkies28.K28Z013.datum851.root
  root2 := Elkies28.K28Z013.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61267, by decide⟩ ⟨61268, by decide⟩ ⟨61269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143836) = [(61267, 2), (61268, 2), (61269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum850 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum851 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum852 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum850 (mem306 Elkies28.K28Z013.datum850 hm0) ⟨61267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum851 (mem306 Elkies28.K28Z013.datum851 hm1) ⟨61268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum852 (mem306 Elkies28.K28Z013.datum852 hm2) ⟨61269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143836

namespace Row143837
local instance : Fact (Nat.Prime 767489) := ⟨Elkies28.K28Z013.datum853.prime⟩
noncomputable def split : SplitData 767489 where
  t0 := Elkies28.K28Z013.datum853.translatedRoot
  t1 := Elkies28.K28Z013.datum854.translatedRoot
  t2 := Elkies28.K28Z013.datum855.translatedRoot
  exponent := Elkies28.K28Z013.datum853.exponent
  root0 := Elkies28.K28Z013.datum853.root
  root1 := Elkies28.K28Z013.datum854.root
  root2 := Elkies28.K28Z013.datum855.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61270, by decide⟩ ⟨61271, by decide⟩ ⟨61272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143837) = [(61270, 2), (61271, 2), (61272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum853 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum854 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum855 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum853 (mem306 Elkies28.K28Z013.datum853 hm0) ⟨61270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum854 (mem306 Elkies28.K28Z013.datum854 hm1) ⟨61271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum855 (mem306 Elkies28.K28Z013.datum855 hm2) ⟨61272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143837

namespace Row143838
local instance : Fact (Nat.Prime 767513) := ⟨Elkies28.K28Z013.datum857.prime⟩
noncomputable def split : SplitData 767513 where
  t0 := Elkies28.K28Z013.datum857.translatedRoot
  t1 := Elkies28.K28Z013.datum858.translatedRoot
  t2 := Elkies28.K28Z013.datum859.translatedRoot
  exponent := Elkies28.K28Z013.datum857.exponent
  root0 := Elkies28.K28Z013.datum857.root
  root1 := Elkies28.K28Z013.datum858.root
  root2 := Elkies28.K28Z013.datum859.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61274, by decide⟩ ⟨61275, by decide⟩ ⟨61276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143838) = [(61274, 2), (61275, 2), (61276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum857 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum858 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum859 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum857 (mem306 Elkies28.K28Z013.datum857 hm0) ⟨61274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum858 (mem306 Elkies28.K28Z013.datum858 hm1) ⟨61275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum859 (mem306 Elkies28.K28Z013.datum859 hm2) ⟨61276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143838

namespace Row143839
local instance : Fact (Nat.Prime 767527) := ⟨Elkies28.K28Z013.datum861.prime⟩
noncomputable def split : SplitData 767527 where
  t0 := Elkies28.K28Z013.datum861.translatedRoot
  t1 := Elkies28.K28Z013.datum862.translatedRoot
  t2 := Elkies28.K28Z013.datum863.translatedRoot
  exponent := Elkies28.K28Z013.datum861.exponent
  root0 := Elkies28.K28Z013.datum861.root
  root1 := Elkies28.K28Z013.datum862.root
  root2 := Elkies28.K28Z013.datum863.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61278, by decide⟩ ⟨61279, by decide⟩ ⟨61280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143839) = [(61278, 2), (61279, 2), (61280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum861 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum862 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum863 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum861 (mem306 Elkies28.K28Z013.datum861 hm0) ⟨61278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum862 (mem306 Elkies28.K28Z013.datum862 hm1) ⟨61279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum863 (mem306 Elkies28.K28Z013.datum863 hm2) ⟨61280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143839

namespace Row143840
local instance : Fact (Nat.Prime 767587) := ⟨Elkies28.K28Z013.datum866.prime⟩
noncomputable def split : SplitData 767587 where
  t0 := Elkies28.K28Z013.datum866.translatedRoot
  t1 := Elkies28.K28Z013.datum867.translatedRoot
  t2 := Elkies28.K28Z013.datum868.translatedRoot
  exponent := Elkies28.K28Z013.datum866.exponent
  root0 := Elkies28.K28Z013.datum866.root
  root1 := Elkies28.K28Z013.datum867.root
  root2 := Elkies28.K28Z013.datum868.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61283, by decide⟩ ⟨61284, by decide⟩ ⟨61285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143840) = [(61283, 2), (61284, 2), (61285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum866 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum867 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum868 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum866 (mem306 Elkies28.K28Z013.datum866 hm0) ⟨61283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum867 (mem306 Elkies28.K28Z013.datum867 hm1) ⟨61284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum868 (mem306 Elkies28.K28Z013.datum868 hm2) ⟨61285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143840

namespace Row143841
local instance : Fact (Nat.Prime 767603) := ⟨Elkies28.K28Z013.datum870.prime⟩
noncomputable def split : SplitData 767603 where
  t0 := Elkies28.K28Z013.datum870.translatedRoot
  t1 := Elkies28.K28Z013.datum871.translatedRoot
  t2 := Elkies28.K28Z013.datum872.translatedRoot
  exponent := Elkies28.K28Z013.datum870.exponent
  root0 := Elkies28.K28Z013.datum870.root
  root1 := Elkies28.K28Z013.datum871.root
  root2 := Elkies28.K28Z013.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61287, by decide⟩ ⟨61288, by decide⟩ ⟨61289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143841) = [(61287, 2), (61288, 2), (61289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum870 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum871 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum872 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum870 (mem306 Elkies28.K28Z013.datum870 hm0) ⟨61287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum871 (mem306 Elkies28.K28Z013.datum871 hm1) ⟨61288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum872 (mem306 Elkies28.K28Z013.datum872 hm2) ⟨61289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143841

namespace Row143842
local instance : Fact (Nat.Prime 767707) := ⟨Elkies28.K28Z013.datum877.prime⟩
noncomputable def split : SplitData 767707 where
  t0 := Elkies28.K28Z013.datum877.translatedRoot
  t1 := Elkies28.K28Z013.datum878.translatedRoot
  t2 := Elkies28.K28Z013.datum879.translatedRoot
  exponent := Elkies28.K28Z013.datum877.exponent
  root0 := Elkies28.K28Z013.datum877.root
  root1 := Elkies28.K28Z013.datum878.root
  root2 := Elkies28.K28Z013.datum879.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61294, by decide⟩ ⟨61295, by decide⟩ ⟨61296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143842) = [(61294, 2), (61295, 2), (61296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum877 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum878 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum879 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum877 (mem306 Elkies28.K28Z013.datum877 hm0) ⟨61294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum878 (mem306 Elkies28.K28Z013.datum878 hm1) ⟨61295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum879 (mem306 Elkies28.K28Z013.datum879 hm2) ⟨61296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143842

namespace Row143843
local instance : Fact (Nat.Prime 767831) := ⟨Elkies28.K28Z013.datum883.prime⟩
noncomputable def split : SplitData 767831 where
  t0 := Elkies28.K28Z013.datum883.translatedRoot
  t1 := Elkies28.K28Z013.datum884.translatedRoot
  t2 := Elkies28.K28Z013.datum885.translatedRoot
  exponent := Elkies28.K28Z013.datum883.exponent
  root0 := Elkies28.K28Z013.datum883.root
  root1 := Elkies28.K28Z013.datum884.root
  root2 := Elkies28.K28Z013.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61300, by decide⟩ ⟨61301, by decide⟩ ⟨61302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143843) = [(61300, 2), (61301, 2), (61302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum883 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum884 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum885 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum883 (mem306 Elkies28.K28Z013.datum883 hm0) ⟨61300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum884 (mem306 Elkies28.K28Z013.datum884 hm1) ⟨61301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum885 (mem306 Elkies28.K28Z013.datum885 hm2) ⟨61302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143843

namespace Row143844
local instance : Fact (Nat.Prime 768101) := ⟨Elkies28.K28Z013.datum895.prime⟩
noncomputable def split : SplitData 768101 where
  t0 := Elkies28.K28Z013.datum895.translatedRoot
  t1 := Elkies28.K28Z013.datum896.translatedRoot
  t2 := Elkies28.K28Z013.datum897.translatedRoot
  exponent := Elkies28.K28Z013.datum895.exponent
  root0 := Elkies28.K28Z013.datum895.root
  root1 := Elkies28.K28Z013.datum896.root
  root2 := Elkies28.K28Z013.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61312, by decide⟩ ⟨61313, by decide⟩ ⟨61314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143844) = [(61312, 2), (61313, 2), (61314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum895 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum896 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum897 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum895 (mem306 Elkies28.K28Z013.datum895 hm0) ⟨61312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum896 (mem306 Elkies28.K28Z013.datum896 hm1) ⟨61313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum897 (mem306 Elkies28.K28Z013.datum897 hm2) ⟨61314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143844

namespace Row143845
local instance : Fact (Nat.Prime 768167) := ⟨Elkies28.K28Z013.datum899.prime⟩
noncomputable def split : SplitData 768167 where
  t0 := Elkies28.K28Z013.datum899.translatedRoot
  t1 := Elkies28.K28Z013.datum900.translatedRoot
  t2 := Elkies28.K28Z013.datum901.translatedRoot
  exponent := Elkies28.K28Z013.datum899.exponent
  root0 := Elkies28.K28Z013.datum899.root
  root1 := Elkies28.K28Z013.datum900.root
  root2 := Elkies28.K28Z013.datum901.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61316, by decide⟩ ⟨61317, by decide⟩ ⟨61318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143845) = [(61316, 2), (61317, 2), (61318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum899 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum900 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum901 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum899 (mem306 Elkies28.K28Z013.datum899 hm0) ⟨61316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum900 (mem306 Elkies28.K28Z013.datum900 hm1) ⟨61317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum901 (mem306 Elkies28.K28Z013.datum901 hm2) ⟨61318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143845

namespace Row143846
local instance : Fact (Nat.Prime 768169) := ⟨Elkies28.K28Z013.datum902.prime⟩
noncomputable def split : SplitData 768169 where
  t0 := Elkies28.K28Z013.datum902.translatedRoot
  t1 := Elkies28.K28Z013.datum903.translatedRoot
  t2 := Elkies28.K28Z013.datum904.translatedRoot
  exponent := Elkies28.K28Z013.datum902.exponent
  root0 := Elkies28.K28Z013.datum902.root
  root1 := Elkies28.K28Z013.datum903.root
  root2 := Elkies28.K28Z013.datum904.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61319, by decide⟩ ⟨61320, by decide⟩ ⟨61321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143846) = [(61319, 2), (61320, 2), (61321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum902 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum903 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum904 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum902 (mem306 Elkies28.K28Z013.datum902 hm0) ⟨61319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum903 (mem306 Elkies28.K28Z013.datum903 hm1) ⟨61320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum904 (mem306 Elkies28.K28Z013.datum904 hm2) ⟨61321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143846

namespace Row143847
local instance : Fact (Nat.Prime 768191) := ⟨Elkies28.K28Z013.datum905.prime⟩
noncomputable def split : SplitData 768191 where
  t0 := Elkies28.K28Z013.datum905.translatedRoot
  t1 := Elkies28.K28Z013.datum906.translatedRoot
  t2 := Elkies28.K28Z013.datum907.translatedRoot
  exponent := Elkies28.K28Z013.datum905.exponent
  root0 := Elkies28.K28Z013.datum905.root
  root1 := Elkies28.K28Z013.datum906.root
  root2 := Elkies28.K28Z013.datum907.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨61322, by decide⟩ ⟨61323, by decide⟩ ⟨61324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143847) = [(61322, 2), (61323, 2), (61324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum905 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum906 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum907 ∈ Elkies28.K28C306.rawData := by simp [Elkies28.K28C306.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z013.datum905 (mem306 Elkies28.K28Z013.datum905 hm0) ⟨61322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum906 (mem306 Elkies28.K28Z013.datum906 hm1) ⟨61323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z013.datum907 (mem306 Elkies28.K28Z013.datum907 hm2) ⟨61324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143847

def part000 : List (Fin 149155) := [rowFin 143748, rowFin 143749, rowFin 143750, rowFin 143751, rowFin 143752, rowFin 143753, rowFin 143754, rowFin 143755, rowFin 143756, rowFin 143757]

def part001 : List (Fin 149155) := [rowFin 143758, rowFin 143759, rowFin 143760, rowFin 143761, rowFin 143762, rowFin 143763, rowFin 143764, rowFin 143765, rowFin 143766, rowFin 143767]

def part002 : List (Fin 149155) := [rowFin 143768, rowFin 143769, rowFin 143770, rowFin 143771, rowFin 143772, rowFin 143773, rowFin 143774, rowFin 143775, rowFin 143776, rowFin 143777]

def part003 : List (Fin 149155) := [rowFin 143778, rowFin 143779, rowFin 143780, rowFin 143781, rowFin 143782, rowFin 143783, rowFin 143784, rowFin 143785, rowFin 143786, rowFin 143787]

def part004 : List (Fin 149155) := [rowFin 143788, rowFin 143789, rowFin 143790, rowFin 143791, rowFin 143792, rowFin 143793, rowFin 143794, rowFin 143795, rowFin 143796, rowFin 143797]

def part005 : List (Fin 149155) := [rowFin 143798, rowFin 143799, rowFin 143800, rowFin 143801, rowFin 143802, rowFin 143803, rowFin 143804, rowFin 143805, rowFin 143806, rowFin 143807]

def part006 : List (Fin 149155) := [rowFin 143808, rowFin 143809, rowFin 143810, rowFin 143811, rowFin 143812, rowFin 143813, rowFin 143814, rowFin 143815, rowFin 143816, rowFin 143817]

def part007 : List (Fin 149155) := [rowFin 143818, rowFin 143819, rowFin 143820, rowFin 143821, rowFin 143822, rowFin 143823, rowFin 143824, rowFin 143825, rowFin 143826, rowFin 143827]

def part008 : List (Fin 149155) := [rowFin 143828, rowFin 143829, rowFin 143830, rowFin 143831, rowFin 143832, rowFin 143833, rowFin 143834, rowFin 143835, rowFin 143836, rowFin 143837]

def part009 : List (Fin 149155) := [rowFin 143838, rowFin 143839, rowFin 143840, rowFin 143841, rowFin 143842, rowFin 143843, rowFin 143844, rowFin 143845, rowFin 143846, rowFin 143847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143748.done (And.intro Row143749.done (And.intro Row143750.done (And.intro Row143751.done (And.intro Row143752.done (And.intro Row143753.done (And.intro Row143754.done (And.intro Row143755.done (And.intro Row143756.done (Row143757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143758.done (And.intro Row143759.done (And.intro Row143760.done (And.intro Row143761.done (And.intro Row143762.done (And.intro Row143763.done (And.intro Row143764.done (And.intro Row143765.done (And.intro Row143766.done (Row143767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143768.done (And.intro Row143769.done (And.intro Row143770.done (And.intro Row143771.done (And.intro Row143772.done (And.intro Row143773.done (And.intro Row143774.done (And.intro Row143775.done (And.intro Row143776.done (Row143777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143778.done (And.intro Row143779.done (And.intro Row143780.done (And.intro Row143781.done (And.intro Row143782.done (And.intro Row143783.done (And.intro Row143784.done (And.intro Row143785.done (And.intro Row143786.done (Row143787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143788.done (And.intro Row143789.done (And.intro Row143790.done (And.intro Row143791.done (And.intro Row143792.done (And.intro Row143793.done (And.intro Row143794.done (And.intro Row143795.done (And.intro Row143796.done (Row143797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143798.done (And.intro Row143799.done (And.intro Row143800.done (And.intro Row143801.done (And.intro Row143802.done (And.intro Row143803.done (And.intro Row143804.done (And.intro Row143805.done (And.intro Row143806.done (Row143807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143808.done (And.intro Row143809.done (And.intro Row143810.done (And.intro Row143811.done (And.intro Row143812.done (And.intro Row143813.done (And.intro Row143814.done (And.intro Row143815.done (And.intro Row143816.done (Row143817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143818.done (And.intro Row143819.done (And.intro Row143820.done (And.intro Row143821.done (And.intro Row143822.done (And.intro Row143823.done (And.intro Row143824.done (And.intro Row143825.done (And.intro Row143826.done (Row143827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143828.done (And.intro Row143829.done (And.intro Row143830.done (And.intro Row143831.done (And.intro Row143832.done (And.intro Row143833.done (And.intro Row143834.done (And.intro Row143835.done (And.intro Row143836.done (Row143837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143838.done (And.intro Row143839.done (And.intro Row143840.done (And.intro Row143841.done (And.intro Row143842.done (And.intro Row143843.done (And.intro Row143844.done (And.intro Row143845.done (And.intro Row143846.done (Row143847.done)))))))))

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
end Elkies28.ScalarShards.G102
