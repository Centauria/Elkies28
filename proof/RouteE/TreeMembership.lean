import K28RawPrimeLookupFinal
import K28Audit.AxiomCheck

/-! Constant-size raw-tree membership proofs for the Route E pilots.

The leaf entries use `List.getElem_mem`; no full raw leaf is unfolded by simp.
The explicit append paths are generic and can be reused by generated roots in
these leaves. -/

namespace Elkies28.RouteE

open Elkies28.K28Column Elkies28.K28OrdinaryPresentation

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

/-- Lift a member of raw leaf 000 through its eight-leaf combine node. -/
theorem mem_t00N000_of_mem_c000 {c : Column}
    (hc : c ∈ Elkies28.K28C000.rawData) :
    c ∈ Elkies28.K28T00N000.rawData := by
  rw [Elkies28.K28T00N000.rawData]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))))))

/-- Lift a member of combine node 000 to the next tree level. -/
theorem mem_t01N000_of_mem_t00N000 {c : Column}
    (hc : c ∈ Elkies28.K28T00N000.rawData) :
    c ∈ Elkies28.K28T01N000.rawData := by
  rw [Elkies28.K28T01N000.rawData]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))))))

/-- Lift a member of level-one node 000 to the complete raw list. -/
theorem mem_rawData_of_mem_t01N000 {c : Column}
    (hc : c ∈ Elkies28.K28T01N000.rawData) : c ∈ rawData := by
  change c ∈ Elkies28.K28T02N000.rawData
  rw [Elkies28.K28T02N000.rawData]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))))))

/-- Any leaf-000 member is a member of the complete raw list. -/
theorem mem_rawData_of_mem_c000 {c : Column}
    (hc : c ∈ Elkies28.K28C000.rawData) : c ∈ rawData :=
  mem_rawData_of_mem_t01N000 (mem_t01N000_of_mem_t00N000 (mem_t00N000_of_mem_c000 hc))

/-- Lift a member of raw leaf 011 through its eight-leaf combine node. -/
theorem mem_t00N001_of_mem_c011 {c : Column}
    (hc : c ∈ Elkies28.K28C011.rawData) :
    c ∈ Elkies28.K28T00N001.rawData := by
  rw [Elkies28.K28T00N001.rawData]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))

/-- Lift combine node 001 through level-one node 000. -/
theorem mem_t01N000_of_mem_t00N001 {c : Column}
    (hc : c ∈ Elkies28.K28T00N001.rawData) :
    c ∈ Elkies28.K28T01N000.rawData := by
  rw [Elkies28.K28T01N000.rawData]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))

/-- Any leaf-011 member is a member of the complete raw list. -/
theorem mem_rawData_of_mem_c011 {c : Column}
    (hc : c ∈ Elkies28.K28C011.rawData) : c ∈ rawData :=
  mem_rawData_of_mem_t01N000 (mem_t01N000_of_mem_t00N001 (mem_t00N001_of_mem_c011 hc))

/-- Checked-in p=29 Datum, at local leaf index 15. -/
theorem ofDatum_datum000_mem_rawData :
    ofDatum Elkies28.K28R000.datum000 ∈ rawData := by
  apply mem_rawData_of_mem_c000
  let xs := Elkies28.K28C000.rawData
  have hlen : xs.length = 200 := by
    exact Elkies28.K28C000.rawData_length
  have hmem : xs[15] ∈ xs := by
    apply List.getElem_mem
  change xs[15] ∈ xs
  exact hmem

/-- Checked-in p=41 Datum, at local leaf index 17. -/
theorem ofDatum_datum002_mem_rawData :
    ofDatum Elkies28.K28R000.datum002 ∈ rawData := by
  apply mem_rawData_of_mem_c000
  let xs := Elkies28.K28C000.rawData
  have hlen : xs.length = 200 := by exact Elkies28.K28C000.rawData_length
  have hmem : xs[17] ∈ xs := by
    apply List.getElem_mem
  change xs[17] ∈ xs
  exact hmem

/-- Checked-in p=41 Datum, at local leaf index 18. -/
theorem ofDatum_datum003_mem_rawData :
    ofDatum Elkies28.K28R000.datum003 ∈ rawData := by
  apply mem_rawData_of_mem_c000
  let xs := Elkies28.K28C000.rawData
  have hlen : xs.length = 200 := by exact Elkies28.K28C000.rawData_length
  have hmem : xs[18] ∈ xs := by
    apply List.getElem_mem
  change xs[18] ∈ xs
  exact hmem

/-- Checked-in p=41 Datum, at local leaf index 19. -/
theorem ofDatum_datum004_mem_rawData :
    ofDatum Elkies28.K28R000.datum004 ∈ rawData := by
  apply mem_rawData_of_mem_c000
  let xs := Elkies28.K28C000.rawData
  have hlen : xs.length = 200 := by exact Elkies28.K28C000.rawData_length
  have hmem : xs[19] ∈ xs := by
    apply List.getElem_mem
  change xs[19] ∈ xs
  exact hmem

/-- Checked-in p=19681 Datum, at local leaf index 39. -/
theorem ofDatum_K28R011_datum024_mem_rawData :
    ofDatum Elkies28.K28R011.datum024 ∈ rawData := by
  apply mem_rawData_of_mem_c011
  let xs := Elkies28.K28C011.rawData
  have hlen : xs.length = 200 := by exact Elkies28.K28C011.rawData_length
  have hmem : xs[39] ∈ xs := by
    apply List.getElem_mem
  change xs[39] ∈ xs
  exact hmem

assert_axioms_only mem_rawData_of_mem_c000
assert_axioms_only mem_rawData_of_mem_c011
assert_axioms_only ofDatum_datum000_mem_rawData
assert_axioms_only ofDatum_datum002_mem_rawData
assert_axioms_only ofDatum_datum003_mem_rawData
assert_axioms_only ofDatum_datum004_mem_rawData
assert_axioms_only ofDatum_K28R011_datum024_mem_rawData

end Elkies28.RouteE
