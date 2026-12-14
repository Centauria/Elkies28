import NonScalar.GeneratedPilotAssembly

namespace Elkies28.NonScalar

set_option maxRecDepth 1000000

/-- Ordinary class relations on the half-open interval `[start, stop)`. -/
def OrdinaryPiOn (start stop : ℕ) : Prop :=
  ∀ i : Fin 149155, start ≤ i.val → i.val < stop →
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0

/-- The interval with equal endpoints is empty. -/
theorem ordinaryPiOn_empty (start : ℕ) : OrdinaryPiOn start start := by
  intro i hstart hi
  exact (Nat.not_lt_of_ge hstart hi).elim

/-- A single row relation proves the relation on its singleton interval. -/
theorem ordinaryPiOn_singleton (i : Fin 149155)
    (hi : Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0) :
    OrdinaryPiOn i.val (i.val + 1) := by
  intro j hstart hstop
  have hji : j = i := Fin.ext (by omega)
  subst j
  exact hi

/-- Adjacent ordinary-relation intervals concatenate. -/
theorem ordinaryPiOn_concat {start mid stop : ℕ}
    (left : OrdinaryPiOn start mid) (right : OrdinaryPiOn mid stop) :
    OrdinaryPiOn start stop := by
  intro i hstart hstop
  rcases Nat.lt_or_ge i.val mid with hi | hi
  · exact left i hstart hi
  · exact right i hi hstop

/-- Row 0 on the interval `[0, 1)`. -/
theorem row00000_ordinaryPiOn : OrdinaryPiOn 0 1 :=
  ordinaryPiOn_singleton ⟨0, by decide⟩ GeneratedPilotAssembly.row00000_ordinaryPi

/-- Row 1 on the interval `[1, 2)`. -/
theorem row00001_ordinaryPiOn : OrdinaryPiOn 1 2 :=
  ordinaryPiOn_singleton ⟨1, by decide⟩ GeneratedPilotAssembly.row00001_ordinaryPi

/-- Row 2 on the interval `[2, 3)`. -/
theorem row00002_ordinaryPiOn : OrdinaryPiOn 2 3 :=
  ordinaryPiOn_singleton ⟨2, by decide⟩ GeneratedPilotAssembly.row00002_ordinaryPi

/-- Row 3 on the interval `[3, 4)`. -/
theorem row00003_ordinaryPiOn : OrdinaryPiOn 3 4 :=
  ordinaryPiOn_singleton ⟨3, by decide⟩ GeneratedPilotAssembly.row00003_ordinaryPi

/-- Row 4 on the interval `[4, 5)`. -/
theorem row00004_ordinaryPiOn : OrdinaryPiOn 4 5 :=
  ordinaryPiOn_singleton ⟨4, by decide⟩ GeneratedPilotAssembly.row00004_ordinaryPi

/-- Row 5 on the interval `[5, 6)`. -/
theorem row00005_ordinaryPiOn : OrdinaryPiOn 5 6 :=
  ordinaryPiOn_singleton ⟨5, by decide⟩ GeneratedPilotAssembly.row00005_ordinaryPi

/-- Row 6 on the interval `[6, 7)`. -/
theorem row00006_ordinaryPiOn : OrdinaryPiOn 6 7 :=
  ordinaryPiOn_singleton ⟨6, by decide⟩ GeneratedPilotAssembly.row00006_ordinaryPi

/-- Row 7 on the interval `[7, 8)`. -/
theorem row00007_ordinaryPiOn : OrdinaryPiOn 7 8 :=
  ordinaryPiOn_singleton ⟨7, by decide⟩ GeneratedPilotAssembly.row00007_ordinaryPi

/-- Row 8 on the interval `[8, 9)`. -/
theorem row00008_ordinaryPiOn : OrdinaryPiOn 8 9 :=
  ordinaryPiOn_singleton ⟨8, by decide⟩ GeneratedPilotAssembly.row00008_ordinaryPi

/-- Row 9 on the interval `[9, 10)`. -/
theorem row00009_ordinaryPiOn : OrdinaryPiOn 9 10 :=
  ordinaryPiOn_singleton ⟨9, by decide⟩ GeneratedPilotAssembly.row00009_ordinaryPi

/-- Row 10 on the interval `[10, 11)`. -/
theorem row00010_ordinaryPiOn : OrdinaryPiOn 10 11 :=
  ordinaryPiOn_singleton ⟨10, by decide⟩ GeneratedPilotAssembly.row00010_ordinaryPi

/-- Row 11 on the interval `[11, 12)`. -/
theorem row00011_ordinaryPiOn : OrdinaryPiOn 11 12 :=
  ordinaryPiOn_singleton ⟨11, by decide⟩ GeneratedPilotAssembly.row00011_ordinaryPi

/-- Row 12 on the interval `[12, 13)`. -/
theorem row00012_ordinaryPiOn : OrdinaryPiOn 12 13 :=
  ordinaryPiOn_singleton ⟨12, by decide⟩ GeneratedPilotAssembly.row00012_ordinaryPi

/-- Row 13 on the interval `[13, 14)`. -/
theorem row00013_ordinaryPiOn : OrdinaryPiOn 13 14 :=
  ordinaryPiOn_singleton ⟨13, by decide⟩ GeneratedPilotAssembly.row00013_ordinaryPi

/-- Row 14 on the interval `[14, 15)`. -/
theorem row00014_ordinaryPiOn : OrdinaryPiOn 14 15 :=
  ordinaryPiOn_singleton ⟨14, by decide⟩ GeneratedPilotAssembly.row00014_ordinaryPi

/-- Row 15 on the interval `[15, 16)`. -/
theorem row00015_ordinaryPiOn : OrdinaryPiOn 15 16 :=
  ordinaryPiOn_singleton ⟨15, by decide⟩ GeneratedPilotAssembly.row00015_ordinaryPi

/-- Row 16 on the interval `[16, 17)`. -/
theorem row00016_ordinaryPiOn : OrdinaryPiOn 16 17 :=
  ordinaryPiOn_singleton ⟨16, by decide⟩ GeneratedPilotAssembly.row00016_ordinaryPi

/-- Row 17 on the interval `[17, 18)`. -/
theorem row00017_ordinaryPiOn : OrdinaryPiOn 17 18 :=
  ordinaryPiOn_singleton ⟨17, by decide⟩ GeneratedPilotAssembly.row00017_ordinaryPi

/-- Row 18 on the interval `[18, 19)`. -/
theorem row00018_ordinaryPiOn : OrdinaryPiOn 18 19 :=
  ordinaryPiOn_singleton ⟨18, by decide⟩ GeneratedPilotAssembly.row00018_ordinaryPi

/-- Row 19 on the interval `[19, 20)`. -/
theorem row00019_ordinaryPiOn : OrdinaryPiOn 19 20 :=
  ordinaryPiOn_singleton ⟨19, by decide⟩ GeneratedPilotAssembly.row00019_ordinaryPi

/-- The first twenty unconditional ordinary relations, assembled as a balanced tree. -/
theorem ordinaryPiOn_0_20 : OrdinaryPiOn 0 20 := by
  have h0_2 : OrdinaryPiOn 0 2 :=
    ordinaryPiOn_concat row00000_ordinaryPiOn row00001_ordinaryPiOn
  have h2_4 : OrdinaryPiOn 2 4 :=
    ordinaryPiOn_concat row00002_ordinaryPiOn row00003_ordinaryPiOn
  have h4_6 : OrdinaryPiOn 4 6 :=
    ordinaryPiOn_concat row00004_ordinaryPiOn row00005_ordinaryPiOn
  have h6_8 : OrdinaryPiOn 6 8 :=
    ordinaryPiOn_concat row00006_ordinaryPiOn row00007_ordinaryPiOn
  have h8_10 : OrdinaryPiOn 8 10 :=
    ordinaryPiOn_concat row00008_ordinaryPiOn row00009_ordinaryPiOn
  have h10_12 : OrdinaryPiOn 10 12 :=
    ordinaryPiOn_concat row00010_ordinaryPiOn row00011_ordinaryPiOn
  have h12_14 : OrdinaryPiOn 12 14 :=
    ordinaryPiOn_concat row00012_ordinaryPiOn row00013_ordinaryPiOn
  have h14_16 : OrdinaryPiOn 14 16 :=
    ordinaryPiOn_concat row00014_ordinaryPiOn row00015_ordinaryPiOn
  have h16_18 : OrdinaryPiOn 16 18 :=
    ordinaryPiOn_concat row00016_ordinaryPiOn row00017_ordinaryPiOn
  have h18_20 : OrdinaryPiOn 18 20 :=
    ordinaryPiOn_concat row00018_ordinaryPiOn row00019_ordinaryPiOn
  have h0_4 : OrdinaryPiOn 0 4 := ordinaryPiOn_concat h0_2 h2_4
  have h4_8 : OrdinaryPiOn 4 8 := ordinaryPiOn_concat h4_6 h6_8
  have h8_12 : OrdinaryPiOn 8 12 := ordinaryPiOn_concat h8_10 h10_12
  have h12_16 : OrdinaryPiOn 12 16 := ordinaryPiOn_concat h12_14 h14_16
  have h16_20 : OrdinaryPiOn 16 20 := ordinaryPiOn_concat h16_18 h18_20
  have h0_8 : OrdinaryPiOn 0 8 := ordinaryPiOn_concat h0_4 h4_8
  have h8_16 : OrdinaryPiOn 8 16 := ordinaryPiOn_concat h8_12 h12_16
  have h0_16 : OrdinaryPiOn 0 16 := ordinaryPiOn_concat h0_8 h8_16
  exact ordinaryPiOn_concat h0_16 h16_20

end Elkies28.NonScalar

