#!/usr/bin/env python3
"""Replay the exact data for the unconditional ordinary K28 class-number bound."""
from residue_lower_certificate import run as residue_lower
from residue_upper_certificate import run as residue_bound
from unit_box_certificate import run as unit_bound


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not use -O: assertions are certificate checks')
    r_num, r_den = residue_bound()
    lo_num, lo_den = residue_lower()
    assert 0 < lo_num * r_den < r_num * lo_den
    print(f'combined: {lo_num}/{lo_den} < residue < {r_num}/{r_den}')
    r_lo, sqrt_hi = unit_bound(32, 72)
    assert r_lo > 0 and r_num > 0 and r_den > 0
    # h is an integer and 4*R*h = residue*sqrt(D).
    h_max = (r_num * sqrt_hi - 1) // (4 * r_lo * r_den)
    print(f'ordinary K28 class number <= {h_max}')
