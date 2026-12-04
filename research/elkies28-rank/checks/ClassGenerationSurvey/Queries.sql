-- Official LMFDB MCP mirror, read-only; queried 2026-12-01.
-- Exact K28 field query: 0 rows.
SELECT label, degree, r2, disc_abs, class_number, class_group, used_grh, coeffs
FROM nf_fields
WHERE degree = 3 AND
  (disc_abs = 306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184::numeric
   OR coeffs = ARRAY[-81734190921553911625559669772737848345984148653181341176726216553622238508296306498,-35676022072134269484503481261046298223875964999429256003,0,1]::numeric[])
LIMIT 10;

-- Exact pinned Elkies curve a-invariants: 0 rows.
SELECT lmfdb_label, lmfdb_iso, conductor, rank, analytic_rank, torsion, ainvs
FROM ec_curvedata
WHERE ainvs = ARRAY[1,-1,1,-20067762415575526585033208209338542750930230312178956502,34481611795030556467032985690390720374855944359319180361266008296291939448732243429]::numeric[]
LIMIT 5;

-- Mirror scope: cubic_fields=1179955,
-- largest_cubic_disc_abs=14947715694942977249258335441928564304852284195782869247146790540602271958792,
-- rows_with_class_number=1110548, rows_marked_used_grh=163104.
SELECT COUNT(*) AS cubic_fields,
       MAX(disc_abs) AS largest_cubic_disc_abs,
       COUNT(class_number) AS rows_with_class_number,
       COUNT(*) FILTER (WHERE used_grh) AS rows_marked_used_grh
FROM nf_fields
WHERE degree = 3;
