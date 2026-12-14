#!/usr/bin/env python3
"""Generate the independent special-column lookup certificate pair.

The implementation lives in generate_lookup.py so ordinary and special entries
share the same pinned-input, retained-column, and raw-tree validation.
"""

from __future__ import annotations

import sys

from generate_lookup import main


if __name__ == "__main__":
    sys.argv.insert(1, "--special")
    raise SystemExit(main())
