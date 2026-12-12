#!/usr/bin/env python3
"""Decode only the first few actual relation rows and their literal keep labels.
This is an arithmetic discovery probe, not a Lean proof of any class relation.
"""
from itertools import islice
import hashlib
import json
from probe_relations import table, matrix, DATA, COLS

if __name__ == '__main__':
    rows = list(islice(matrix(), 16))
    keep = table(DATA / 'Projection.lean', 'keepCodePage', COLS, 64, 17)
    inverse = {raw: retained for retained, raw in enumerate(keep)}
    result = {
        'source': 'literal FullData.Payload and FullData.Projection',
        'parsed_first_rows': rows,
        'raw1917_retained_coordinate': inverse.get(1917),
        'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in (DATA / 'Payload.lean', DATA / 'Projection.lean')},
        'caveat': 'decoded data only, no principal valuation or complete row theorem',
    }
    print(json.dumps(result, indent=2))
