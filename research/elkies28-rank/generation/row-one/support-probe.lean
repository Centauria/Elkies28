import K28LocalizedFiniteSparseSupport
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
namespace Elkies28.RowOneSupportProbe
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR

private def rawCoord : Fin 13 → Fin 92945 :=
  ![25, 41, 92, 113, 215, 355, 1387, 2909, 13346, 15644, 19120, 32092, 51875]

private def retained : Fin 13 → Fin 92638 :=
  ![25, 41, 92, 113, 215, 355, 1387, 2909, 13346, 15644, 19120, 32092, 51866]

private def bad : Fin 10 → Fin 92945 := ![0, 1, 2, 6, 8, 9, 10, 12, 13, 14]

private def entries : List Entry :=
  [(0,2), (1,21), (2,2), (6,5), (8,5), (9,3), (10,5), (12,5), (13,3), (14,2),
    (25,2), (41,2), (92,2), (113,2), (215,2), (355,2), (1387,2), (2909,2),
    (13346,2), (15644,2), (19120,2), (32092,2), (51875,2)]

private theorem keep_eq (i : Fin 13) : FullData.keep (retained i) = rawCoord i := by
  fin_cases i <;> decide +kernel

/-- Exact checked support component for the second controlled source row. -/
theorem support_partition : ∀ e ∈ entries,
    (∃ j, e.1 = (FullData.keep (retained j)).val) ∨ (∃ j, e.1 = (bad j).val) := by
  intro e he
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · exact Or.inr ⟨8, rfl⟩
  · exact Or.inr ⟨9, rfl⟩
  · refine Or.inl ⟨0, ?_⟩
    rw [keep_eq (0 : Fin 13)]; rfl
  · refine Or.inl ⟨1, ?_⟩
    rw [keep_eq (1 : Fin 13)]; rfl
  · refine Or.inl ⟨2, ?_⟩
    rw [keep_eq (2 : Fin 13)]; rfl
  · refine Or.inl ⟨3, ?_⟩
    rw [keep_eq (3 : Fin 13)]; rfl
  · refine Or.inl ⟨4, ?_⟩
    rw [keep_eq (4 : Fin 13)]; rfl
  · refine Or.inl ⟨5, ?_⟩
    rw [keep_eq (5 : Fin 13)]; rfl
  · refine Or.inl ⟨6, ?_⟩
    rw [keep_eq (6 : Fin 13)]; rfl
  · refine Or.inl ⟨7, ?_⟩
    rw [keep_eq (7 : Fin 13)]; rfl
  · refine Or.inl ⟨8, ?_⟩
    rw [keep_eq (8 : Fin 13)]; rfl
  · refine Or.inl ⟨9, ?_⟩
    rw [keep_eq (9 : Fin 13)]; rfl
  · refine Or.inl ⟨10, ?_⟩
    rw [keep_eq (10 : Fin 13)]; rfl
  · refine Or.inl ⟨11, ?_⟩
    rw [keep_eq (11 : Fin 13)]; rfl
  · refine Or.inl ⟨12, ?_⟩
    rw [keep_eq (12 : Fin 13)]; rfl

assert_axioms_only support_partition
#print support_partition
end Elkies28.RowOneSupportProbe
