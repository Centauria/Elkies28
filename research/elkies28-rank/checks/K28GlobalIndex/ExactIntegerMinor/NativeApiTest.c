/* Bounded native C ABI test: no K28 source matrices, receipts, or writes.
 * Compile with the FLINT 3.6.0 headers and flint-imports.lib, then prepend
 * the matching runtime directory (which supplies libflint.dll and its
 * Winpthread/GMP/MPFR/OpenBLAS dependencies) to PATH.
 * On the reviewed native Windows ABI the two 1x1 proved determinant calls
 * return 59 and -59. Division/sign checks below are independent expectations.
 */
#include <assert.h>
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <flint.h>
#include <fmpz.h>
#include <fmpz_mat.h>

#if !defined(_WIN32)
#error "This small C test targets the reviewed native Windows FLINT ABI."
#endif
static_assert(sizeof(long) == 4 && sizeof(ulong) == 8 && sizeof(slong) == 8,
              "checked FLINT 3.6.0 native Windows ABI required");

int main(void) {
    fmpz_t d, q, r, det, negative;
    fmpz_mat_t matrix;
    char *text;
    int elements[4] = {59, -59, 0, 0};
    flint_set_num_threads(2);
    assert(flint_get_num_threads() == 2);
    assert(strcmp(FLINT_VERSION, "3.6.0") == 0);
    fmpz_init(d);
    fmpz_init(q);
    fmpz_init(r);
    fmpz_init(det);
    fmpz_init(negative);
    for (slong i = 0; i < 2; ++i) {
        fmpz_mat_init(matrix, 1, 1);
        fmpz_set_si(fmpz_mat_entry(matrix, 0, 0), elements[i * 2]);
        fmpz_set_si(d, elements[i * 2]);
        fmpz_mat_det_modular_given_divisor(det, matrix, d, 1);
        fmpz_set_si(q, elements[i * 2]);
        assert(fmpz_cmp(det, q) == 0);
        fmpz_neg(negative, det);
        fmpz_set_si(q, elements[i * 2 + 1]);
        assert(fmpz_cmp(negative, q) == 0);
        fmpz_mat_clear(matrix);
    }
    assert(fmpz_set_str(d, "1073741824", 10) == 0);
    fmpz_set_si(det, -8589934592);
    fmpz_tdiv_qr(q, r, det, d);
    fmpz_set_si(negative, -8);
    assert(fmpz_cmp(q, negative) == 0);
    assert(fmpz_fdiv_ui(det, 17) == 15);  /* -8589934592 = -505290271*17 + 15. */
    fmpz_abs(negative, det);
    assert(fmpz_cmp_ui(negative, 8589934592) == 0);
    assert(fmpz_cmp_ui(q, 9) < 0);
    assert(fmpz_get_ui(r) == 0 && fmpz_sgn(r) == 0);
    text = fmpz_get_str(NULL, 10, q);
    assert(text != NULL && strcmp(text, "-8") == 0);
    flint_free(text);
    text = fmpz_get_str(NULL, 10, det);
    assert(text != NULL && strcmp(text, "-8589934592") == 0);
    flint_free(text);
    fmpz_clear(negative);
    fmpz_clear(det);
    fmpz_clear(r);
    fmpz_clear(q);
    fmpz_clear(d);
    puts("NATIVE_INTEGER_API_TEST_OK proved_1=1 small_det=59,0 scalar_division=yes large_det=0 writes=0");
    return 0;
}
