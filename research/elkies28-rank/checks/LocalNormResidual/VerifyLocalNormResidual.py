#!/usr/bin/env python3
"""Independent exhaustive-set verifier; deliberately uses no RREF/nullspace code."""
from pathlib import Path
import hashlib, itertools, json

SRC = Path(__file__).with_name('local_blocks.json')
CERT = Path(__file__).with_name('LocalNormResidual.json')
raw = SRC.read_bytes()
source = json.loads(raw)
cert = json.loads(CERT.read_text())
assert cert['source_sha256'] == hashlib.sha256(raw).hexdigest()


def enc(v):
    return sum(x << i for i, x in enumerate(v))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) & 1


def span(basis, n):
    return {enc([sum(bits[j]*basis[j][i] for j in range(len(basis))) & 1
                 for i in range(n)])
            for bits in itertools.product((0, 1), repeat=len(basis))}


def dim_of_f2_set(s):
    assert len(s) & (len(s)-1) == 0
    return len(s).bit_length()-1


totals = [0, 0, 0]
for place, rec in cert['places'].items():
    n = rec['ambient_dimension']
    N = rec['norm_matrix_N']
    Z = rec['norm_kernel_row_basis_Z_chi_equals_Z_transpose_zeta']
    R = rec['independent_residual_checks_RREF']
    B = [v for _, v in source[place]['basis_witness_x_and_coordinates']]
    H = source[place]['parity_check_rows_H']
    selected = rec['independent_original_H_row_indices_zero_based']
    Hsel = [H[i] for i in selected]
    assert Hsel == rec['independent_original_H_rows']
    Rsel = rec['independent_original_H_rows_in_Z_coordinates']
    universe = list(itertools.product((0, 1), repeat=n))
    K = {enc(v) for v in universe if all(dot(row, v) == 0 for row in N)}
    W = span(B, n)
    HK = {enc(v) for v in universe if all(dot(row, v) == 0 for row in H)}
    assert W <= K
    assert HK == W
    assert K == span(Z, n)
    assert len(Z) == dim_of_f2_set(K)
    assert len(B) == dim_of_f2_set(W)
    assert rec['norm_kernel_dimension'] == dim_of_f2_set(K)
    assert rec['kummer_image_dimension'] == dim_of_f2_set(W)
    assert rec['residual_rank'] == dim_of_f2_set(K)-dim_of_f2_set(W)
    images = set()
    residual_kernel = set()
    for zeta in itertools.product((0, 1), repeat=len(Z)):
        chi = [sum(zeta[j]*Z[j][i] for j in range(len(Z))) & 1 for i in range(n)]
        assert all(dot(row, chi) == 0 for row in N)
        image = tuple(dot(row, list(zeta)) for row in R)
        selected_image = tuple(dot(row, list(zeta)) for row in Rsel)
        images.add(image)
        if not any(image):
            residual_kernel.add(enc(chi))
        assert (not any(image)) == (not any(selected_image))
        assert (not any(selected_image)) == all(dot(row, chi) == 0 for row in Hsel)
        assert (not any(image)) == all(dot(row, chi) == 0 for row in H)
    assert dim_of_f2_set(images) == rec['residual_rank']
    assert residual_kernel == W
    sw = rec['strict_witness_in_norm_kernel_not_kummer_image']['ambient_coordinates']
    assert enc(sw) in K-W
    print(place, '|K|=', len(K), '|W|=', len(W), '|residual image|=', len(images),
          'strict witness=', enc(sw) in K-W)
    totals[0] += dim_of_f2_set(K)
    totals[1] += dim_of_f2_set(W)
    totals[2] += rec['residual_rank']
assert totals == [16, 8, 8]
assert cert['totals_excluding_2']['norm_kernel'] == 16
assert cert['totals_excluding_2']['kummer'] == 8
assert cert['totals_excluding_2']['residual'] == 8
print('PASS: exhaustive ambient norms, Kummer spans and residual images; totals K/W/residual =', totals)
