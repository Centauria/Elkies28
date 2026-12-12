import FinalLogic

/- External source-data inspection only; this is not a rank or arithmetic proof. -/
#eval do
  let rows := (List.range (KrylovData.pivotCount + KrylovData.d)).map
    KrylovData.relevantRow
  let early := rows.filter (fun r => r < 77103)
  let tail := rows.filter (fun r => r ≥ 133640)
  let middle := rows.filter (fun r => r ≥ 77103 ∧ r < 133640)
  IO.println s!"rows={rows.length}, prefix_count={early.length}, scalar_tail_count={tail.length}"
  IO.println s!"middle_count={middle.length}, maximum={rows.max?}"
  IO.println s!"first_prefix={rows.take 20}"
  IO.println s!"first_middle={middle.take 100}"
  IO.println s!"first_scalar_tail={tail.take 100}"
  IO.println s!"out_of_range={(rows.filter (fun r => r ≥ 149155)).length}"
