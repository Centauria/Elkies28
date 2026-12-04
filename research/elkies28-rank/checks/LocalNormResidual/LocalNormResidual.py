#!/usr/bin/env python3
"""Restrict the certified local Kummer checks to the local norm-square kernels.

Input is the old smx374fh8/m4 local_blocks.json.  No local point scan, class
number computation, GRH assumption or global Selmer assertion is made here.
"""
from pathlib import Path
import argparse, hashlib, itertools, json


def rref(rows, ncols):
    a = [list(map(int, r)) for r in rows]
    assert all(len(r) == ncols for r in a)
    r, pivots = 0, []
    for c in range(ncols):
        q = next((i for i in range(r, len(a)) if a[i][c]), None)
        if q is None:
            continue
        a[r], a[q] = a[q], a[r]
        for i in range(len(a)):
            if i != r and a[i][c]:
                a[i] = [x ^ y for x, y in zip(a[i], a[r])]
        pivots.append(c)
        r += 1
    return a[:r], pivots


def rank(rows, ncols=None):
    if ncols is None:
        ncols = len(rows[0]) if rows else 0
    return len(rref(rows, ncols)[0])


def bit_rank(rows):
    basis = {}
    for row in rows:
        z = sum((int(v) & 1) << i for i, v in enumerate(row))
        while z:
            k = z.bit_length() - 1
            if k in basis:
                z ^= basis[k]
            else:
                basis[k] = z
                break
    return len(basis)


def nullspace(rows, ncols):
    red, pivots = rref(rows, ncols)
    out = []
    for f in (c for c in range(ncols) if c not in pivots):
        z = [0] * ncols
        z[f] = 1
        for i, c in enumerate(pivots):
            z[c] = red[i][f]
        out.append(z)
    return out


def mv(row, v):
    return sum(a * b for a, b in zip(row, v)) & 1


def mm(a, b):
    """Product A*B^T, with both A and B stored by rows."""
    assert all(len(arow) == len(brow) for arow in a for brow in b)
    return [[mv(row, brow) for brow in b] for row in a]


def lincomb(bits, basis):
    return [sum(bits[j] * basis[j][i] for j in range(len(basis))) & 1
            for i in range(len(basis[0]))]


def coordinates(v, basis):
    matches = [bits for bits in itertools.product((0, 1), repeat=len(basis))
               if lincomb(bits, basis) == v]
    assert len(matches) == 1, (v, basis, matches)
    return list(matches[0])


def norm_matrix(place, efs):
    if place == 'infinity':
        assert efs == [('real', 1), ('real', 1), ('real', 1)]
        return [[1, 1, 1]]
    rows = [[], []]
    for e, f in efs:
        assert e == 1
        rows[0] += [f & 1, 0]
        # chi_p(N_{F_{p^f}/F_p}(u)) = chi_{p^f}(u), for every f.
        rows[1] += [0, 1]
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--source', default='../../smx374fh8/m4/local_blocks.json')
    ap.add_argument('--output', default='LocalNormResidual.json')
    args = ap.parse_args()
    source = Path(args.source)
    raw = source.read_bytes()
    blocks = json.loads(raw)
    metadata = {
        '3': [(1, 1), (1, 1), (1, 1)],
        '5': [(1, 1), (1, 1), (1, 1)],
        '7': [(1, 1), (1, 2)],
        '11': [(1, 1), (1, 2)],
        '13': [(1, 1), (1, 2)],
        'infinity': [('real', 1), ('real', 1), ('real', 1)],
    }
    out = {
        'scope': 'Exact odd-place and real local norm-kernel calculation; no global rank bound.',
        'source': str(source),
        'source_sha256': hashlib.sha256(raw).hexdigest(),
        'norm_coordinate_convention_odd_p': '(sum f_v*valuation_v, sum residue_character_v) mod 2',
        'places': {},
    }
    totals = dict(ambient=0, norm_rank=0, norm_kernel=0, kummer=0, residual=0)
    for place, efs in metadata.items():
        block = blocks[place]
        b = [v for _, v in block['basis_witness_x_and_coordinates']]
        h = block['parity_check_rows_H']
        n = block['ambient_dimension']
        w = len(b)
        assert w == block['local_Kummer_image_dimension']
        nrm = norm_matrix(place, efs)
        nr = rank(nrm, n)
        z = nullspace(nrm, n)
        k = len(z)
        assert k == n - nr
        assert nr == bit_rank(nrm) and rank(b, n) == bit_rank(b)
        assert rank(h, n) == n - w
        assert all(v == 0 for v in sum(mm(nrm, b), []))       # W subset ker N
        assert all(v == 0 for v in sum(mm(h, b), []))         # W subset ker H
        # rank(H)=n-w and H*B^T=0 imply right kernel H is exactly W.
        assert rank(h, n) + rank(b, n) == n
        # H restricted to the norm kernel, in the coordinates chi=Z^T*zeta.
        r = mm(h, z)
        rr, rpiv = rref(r, k)
        residual = len(rr)
        assert residual == k - w
        assert residual == bit_rank(r)
        # Select original H rows whose restrictions form a basis.  On ker N,
        # these rows alone are equivalent to all old local Kummer checks.
        selected = []
        for i in range(len(r)):
            if bit_rank([r[j] for j in selected] + [r[i]]) > len(selected):
                selected.append(i)
        assert len(selected) == residual
        r_selected = [r[i] for i in selected]
        wcoords = [coordinates(v, z) for v in b]
        assert all(mv(row, zeta) == 0 for row in r for zeta in wcoords)
        # Exhaustive check: on ker N, ker R=ker R_ind=ker H=W.
        strict = None
        for zeta in itertools.product((0, 1), repeat=k):
            chi = lincomb(zeta, z)
            old_zero = all(mv(row, chi) == 0 for row in h)
            new_zero = all(mv(row, zeta) == 0 for row in r)
            independent_zero = all(mv(row, zeta) == 0 for row in rr)
            selected_zero = all(mv(row, zeta) == 0 for row in r_selected)
            assert old_zero == new_zero == independent_zero == selected_zero
            assert all(mv(row, chi) == 0 for row in nrm)
            assert old_zero == any(chi == v for v in
                                   (lincomb(bits, b) for bits in itertools.product((0, 1), repeat=w)))
            if not old_zero and strict is None:
                strict = {'norm_kernel_coordinates': list(zeta),
                          'ambient_coordinates': chi,
                          'nonzero_old_checks': [i for i, row in enumerate(h) if mv(row, chi)]}
        assert strict is not None
        rec = {
            'decomposition_e_f': efs,
            'ambient_dimension': n,
            'norm_matrix_N': nrm,
            'norm_rank': nr,
            'norm_kernel_dimension': k,
            'norm_kernel_row_basis_Z_chi_equals_Z_transpose_zeta': z,
            'kummer_image_dimension': w,
            'kummer_basis_in_Z_coordinates': wcoords,
            'restricted_old_checks_H_times_Z_transpose': r,
            'independent_residual_checks_RREF': rr,
            'independent_original_H_row_indices_zero_based': selected,
            'independent_original_H_rows': [h[i] for i in selected],
            'independent_original_H_rows_in_Z_coordinates': r_selected,
            'residual_rank': residual,
            'quotient_dimension_norm_kernel_mod_kummer': k - w,
            'strict_witness_in_norm_kernel_not_kummer_image': strict,
            'exhaustive_coordinate_check': True,
            'two_rank_methods_agree': True,
        }
        out['places'][place] = rec
        totals['ambient'] += n
        totals['norm_rank'] += nr
        totals['norm_kernel'] += k
        totals['kummer'] += w
        totals['residual'] += residual
    assert totals['ambient'] - totals['norm_rank'] == totals['norm_kernel']
    assert totals['norm_kernel'] - totals['kummer'] == totals['residual']
    out['totals_excluding_2'] = totals
    target = Path(args.output)
    target.write_text(json.dumps(out, indent=2) + '\n')
    print('source sha256:', out['source_sha256'])
    for place, rec in out['places'].items():
        print(f"v={place}: ambient={rec['ambient_dimension']} norm-rank={rec['norm_rank']} "
              f"norm-kernel={rec['norm_kernel_dimension']} Kummer={rec['kummer_image_dimension']} "
              f"residual={rec['residual_rank']}")
        print('  N =', rec['norm_matrix_N'])
        print('  R =', rec['independent_residual_checks_RREF'])
        print('  selected original H rows =', rec['independent_original_H_row_indices_zero_based'])
        print('  strict witness chi =', strict if False else
              rec['strict_witness_in_norm_kernel_not_kummer_image']['ambient_coordinates'])
    print('totals excluding 2:', totals)
    print('output:', target)


if __name__ == '__main__':
    main()
