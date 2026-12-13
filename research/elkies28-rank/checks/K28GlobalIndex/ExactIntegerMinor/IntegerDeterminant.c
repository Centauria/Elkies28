/* Exact integer determinant of the already unit-reduced K28 selected core.
   The full core is read into fmpz_mat and evaluated by the FLINT C API with
   arguments (det,a,d,1); the executable statement is validated by replay.py.
   Here proved=1. The divisor is parsed from the explicit primitive relation.
   This is an EXTERNAL FLINT software computation, not a Lean kernel certificate.

   Reusable input API (eight arguments, no implicit defaults):
     IntegerDeterminant CORE CORE.map CORE.index PRIMITIVE OLD_MOD_RECEIPT
                        FRESH_OUTPUT_RECEIPT THREADS
   THREADS is explicitly in [1,8]. FRESH_OUTPUT_RECEIPT must not exist.
   This producer does NOT accept a receipt as a shortcut for recomputation.
   CORE columns are local retained-order offsets, not original sparse IDs.
   The primitive prefix is read through a decimal fmpz parser. The previous
   modular receipt is checked for sign/residue/rank after the exact calculation.
   The full primitive vector relation belongs to a separate exact component;
   neither input is an implicit source-matrix proof supplied by this program.
   Source lineage: completed eight-thread .scratch/integer_determinant8.c.
   Only qualification/validation/reporting guards were changed in this copy. */

#include <flint.h>
#include <fmpz.h>
#include <fmpz_mat.h>
#include <limits.h>
#if defined(_WIN32)
static_assert(sizeof(long) == 4 && sizeof(ulong) == 8 && sizeof(slong) == 8,
              "reviewed native Windows FLINT 3.6.0 ABI required");
#else
#error "This reviewed build path requires native Windows and FLINT 3.6.0"
#endif
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <errno.h>
#include <ctype.h>
#include <time.h>

typedef unsigned char byte;
static void require(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "INTEGER_CORE_ERROR %s\n", message);
        exit(1);
    }
}
static FILE *reader(const char *path)
{
    FILE *file = fopen(path, "rb");
    require(file != NULL, "cannot open input file");
    return file;
}
static void close_ok(FILE *file, const char *message)
{
    require(file != NULL && fclose(file) == 0, message);
}
static void token(FILE *file, char *buffer)
{
    require(fscanf(file, "%63s", buffer) == 1, "missing or overlong input token");
}
static long long number(FILE *file)
{
    char buffer[64], *end;
    long long value;
    token(file, buffer);
    errno = 0;
    value = strtoll(buffer, &end, 10);
    require(!errno && *end == 0 && end != buffer, "invalid or overflowing integer token");
    return value;
}
static void expect_token(FILE *file, const char *expected)
{
    char buffer[64];
    token(file, buffer);
    require(strcmp(buffer, expected) == 0, "unexpected input format token");
}

static void named_receipt_field(const char *path, const char *wanted, char *answer)
{
    FILE *file = reader(path);
    char line[256], tag[128], value[128], extra[8];
    int header = 0, found = 0;
    while (fgets(line, sizeof(line), file) != NULL) {
        require(strchr(line, '\n') != NULL || feof(file), "overlong old modular receipt line");
        if (!header) {
            require(strcmp(line, "K28_SELECTED_MODDET1\n") == 0, "wrong old modular receipt header");
            header = 1;
            continue;
        }
        require(sscanf(line, "%127s %127s %7s", tag, value, extra) == 2, "bad old modular receipt line");
        if (strcmp(tag, wanted) == 0) {
            require(!found, "duplicate requested field in old modular receipt");
            strcpy(answer, value);
            found = 1;
        }
    }
    require(feof(file) && header && found, "missing old modular receipt field");
    close_ok(file, "old modular receipt close failure");
}
static long long named_receipt_integer(const char *path, const char *wanted)
{
    char value[128], *end;
    long long result;
    named_receipt_field(path, wanted, value);
    errno = 0;
    result = strtoll(value, &end, 10);
    require(!errno && *end == 0 && end != value, "bad old modular receipt integer");
    return result;
}

/* Consume the selected/core row and column labels and audit the cofactor sign. */
static void consume_index_signs(FILE *file)
{
    char line[256], tag[64], extra[64];
    int sign, unit = 0, cofactor = 0, output = 0, total = 0;
    long long pivots = -1, additions = -1;
    while (fgets(line, sizeof(line), file) != NULL) {
        require(strchr(line, '\n') != NULL || feof(file), "overlong selected/core metadata line");
        /* number() / expect_token() leave the terminating newline unread.
           It is an empty metadata line, not an invalid numeric record. */
        if (strspn(line, " \t\r\n") == strlen(line)) continue;
        {
            const char *prefix = NULL;
            if (strncmp(line, "physical_row_permutation ", 25) == 0)
                prefix = "physical_row_permutation identity_after_pivot_row_deletion";
            else if (strncmp(line, "output_column_order ", 20) == 0)
                prefix = "output_column_order ascending_original_column_labels";
            else if (strncmp(line, "RELATION ", 9) == 0)
                prefix = "RELATION det_selected = (-1) * det_core";
            if (prefix != NULL) {
                size_t length = strlen(prefix);
                require(strncmp(line, prefix, length) == 0, "wrong selected/core layout record");
                require(strspn(line + length, "\r\n") == strlen(line + length), "trailing selected/core record data");
                continue;
            }
        }
        if (sscanf(line, "%63s %d %63s", tag, &sign, extra) != 2 || (sign != 1 && sign != -1)) {
            long long scalar;
            char tail[16];
            require(sscanf(line, "%63s %lld %15s", tag, &scalar, tail) == 2, "invalid selected/core metadata");
            if (strcmp(tag, "pivots") == 0) pivots = scalar;
            else if (strcmp(tag, "row_additions") == 0) additions = scalar;
            else require(0, "unknown numeric selected/core metadata");
            continue;
        }
        if (strcmp(tag, "pivot_unit_sign") == 0) { require(!unit, "duplicate unit sign"); unit = sign; }
        else if (strcmp(tag, "active_label_cofactor_sign") == 0) { require(!cofactor, "duplicate cofactor sign"); cofactor = sign; }
        else if (strcmp(tag, "core_output_row_permutation_sign") == 0) { require(!output, "duplicate output sign"); output = sign; }
        else if (strcmp(tag, "selected_to_core_det_sign") == 0) { require(!total, "duplicate total sign"); total = sign; }
        else require(0, "unexpected selected/core sign tag");
    }
    require(feof(file) && unit && cofactor && output == 1 && total == -1,
            "missing/wrong selected/core signs");
    require(unit * cofactor * output == -1,
            "selected determinant must be negative core determinant");
    require(pivots == 76892 && additions == 1418963, "wrong literal unit tape counts");
    close_ok(file, "selected/core metadata close failure");
}

static int input_is_prime(ulong p)
{
    ulong q;
    if (p < 2) return 0;
    if (p % 2 == 0) return p == 2;
    for (q = 3; q <= p / q; q += 2) if (p % q == 0) return 0;
    return 1;
}

static void exact_decimal_line(FILE *file, const char *tag, const fmpz_t value)
{
    char *text = fmpz_get_str(NULL, 10, value);
    require(text != NULL, "fmpz_get_str returned NULL");
    require(fprintf(file, "%s %s\n", tag, text) > 0, "failed to write exact integer field");
    flint_free(text);
}

/* The 10711-digit positive denominator is an ASCII token, not a native
   serialized fmpz.  Use bounded dynamic token input followed by the simple
   fmpz_set_str API; avoid the crashing fmpz_fread path in this DLL build. */
static void positive_fmpz_token(FILE *file, fmpz_t value)
{
    size_t used = 0, capacity = 128;
    int c;
    char *text = (char *)malloc(capacity);
    require(text != NULL, "cannot allocate primitive denominator token");
    do {
        c = fgetc(file);
        require(c != EOF, "missing primitive denominator token");
    } while (isspace(c));
    while (c != EOF && !isspace(c)) {
        require(c >= '0' && c <= '9', "nondigit in positive primitive denominator");
        if (used + 1 >= capacity) {
            char *larger;
            require(capacity <= SIZE_MAX / 2, "primitive denominator token too large");
            capacity *= 2;
            larger = (char *)realloc(text, capacity);
            require(larger != NULL, "cannot grow primitive denominator token");
            text = larger;
        }
        text[used++] = (char)c;
        c = fgetc(file);
    }
    require(used > 0 && !ferror(file), "primitive denominator token read failure");
    text[used] = '\0';
    require(fmpz_set_str(value, text, 10) == 0 && fmpz_sgn(value) > 0,
            "invalid positive primitive denominator");
    free(text);
}

int main(int argc, char **argv)
{
    FILE *core, *map, *index, *primitive, *output;
    slong n, nc, i, j, previous;
    slong *row_labels = NULL, *column_labels = NULL;
    fmpz_mat_t a;
    fmpz_t det, det_b, abs_b, d, q, remainder;
    long long old_core, old_selected, old_lu, old_rank, k, nnz = 0;
    long long prime;
    ulong core_residue, selected_residue;
    double cpu_seconds;
    clock_t before;
    /* Relative sign is checked repeatedly in consume_index_signs and the old
       modular input; it is not a source-level substitute for that metadata. */
    long long requested_threads;
    char *thread_end = NULL;
    require(argc == 8,
            "usage: integer_determinant CORE CORE.map CORE.index PRIMITIVE OLD_MOD_RECEIPT FRESH_OUTPUT_RECEIPT THREADS");
    errno = 0;
    requested_threads = strtoll(argv[7], &thread_end, 10);
    require(!errno && *thread_end == '\0' && thread_end != argv[7]
            && 1 <= requested_threads && requested_threads <= 8,
            "thread budget must be an integer in [1,8]");

    core = reader(argv[1]);
    n = (slong)number(core);
    nc = (slong)number(core);
    require(n == 15746 && n == nc, "core CSR is not the reviewed 15746-square");
    map = reader(argv[2]);
    require((slong)number(map) == n && (slong)number(map) == n, "core.map wrong square size");
    row_labels = (slong *)malloc((size_t)n * sizeof(slong));
    column_labels = (slong *)malloc((size_t)n * sizeof(slong));
    require(row_labels != NULL && column_labels != NULL, "cannot allocate label vectors");
    previous = -1;
    for (i = 0; i < n; ++i) {
        row_labels[i] = (slong)number(map);
        require(row_labels[i] > previous && row_labels[i] < 92638, "bad selected B physical row labels");
        previous = row_labels[i];
    }
    previous = -1;
    for (i = 0; i < n; ++i) {
        column_labels[i] = (slong)number(map);
        require(column_labels[i] > previous && column_labels[i] < 92638, "bad retained column labels");
        previous = column_labels[i];
    }
    close_ok(map, "core map close failure");

    index = reader(argv[3]);
    expect_token(index, "K28SELECTEDCORE1");
    require(number(index) == n && number(index) == n, "index size differs from core");
    expect_token(index, "original_selected_row_ids");
    for (i = 0; i < n; ++i) require(number(index) == row_labels[i], "selected B row labels differ from map");
    expect_token(index, "original_retained_column_ids");
    for (i = 0; i < n; ++i) require(number(index) == column_labels[i], "retained B columns differ from map");
    consume_index_signs(index);

    /* Read only the validated primitive certificate's positive scalar denominator.
       A separate exact integer-vector replay handles c and the Bezout identity. */
    primitive = reader(argv[4]);
    expect_token(primitive, "K28PRIMITIVE1");
    expect_token(primitive, "selected_rows");
    require(number(primitive) == 92638, "primitive selected row count mismatch");
    expect_token(primitive, "excluded_row");
    require(number(primitive) == 4, "primitive excluded original A row mismatch");
    expect_token(primitive, "denominator");
    fmpz_init(d);
    positive_fmpz_token(primitive, d);
    close_ok(primitive, "primitive denominator close failure");

    /* Cross-check, not a substitute for the integer calculation. */
    prime = named_receipt_integer(argv[5], "prime");
    require(prime > 2 && prime < 2147483648LL && input_is_prime((ulong)prime), "bad prime in modular cross-check");
    old_core = named_receipt_integer(argv[5], "core_det_mod_prime");
    old_lu = named_receipt_integer(argv[5], "independent_lu_det_mod_prime");
    old_selected = named_receipt_integer(argv[5], "selected_det_mod_prime");
    old_rank = named_receipt_integer(argv[5], "rank_mod_prime");
    require(old_core == old_lu && old_core > 0 && old_core < prime && old_rank == n,
            "wrong old core/LU determinant or rank cross-check");
    require(old_selected == (prime - old_core) % prime, "old selected/core sign mismatch");
    named_receipt_field(argv[5], "relative_sign", (char[64]){0});
    {
        char sign_text[64];
        named_receipt_field(argv[5], "relative_sign", sign_text);
        require(strcmp(sign_text, "-1") == 0, "old modular receipt has wrong sign");
        named_receipt_field(argv[5], "STATUS", sign_text);
        require(strcmp(sign_text, "exact_modular_nonzero_candidate_only_no_integer_determinant") == 0,
                "old modular receipt status invalid");
    }

    flint_set_num_threads((int)requested_threads);
    require(flint_get_num_threads() == requested_threads, "FLINT thread budget not honored");
    printf("INTEGER_CORE_START n=%lld primitive_d_bits=%llu flint=%s threads=%lld\n",
           (long long)n, (unsigned long long)fmpz_bits(d), FLINT_VERSION,
           (long long)flint_get_num_threads());
    fflush(stdout);

    fmpz_mat_init(a, n, n);
    fmpz_mat_zero(a); /* Do not assume allocator initialization of sparse entries. */
    require(a->r == n && a->c == n && a->stride == n, "fmpz_mat storage ABI mismatch");
    for (i = 0; i < n; ++i) {
        k = number(core);
        require(k >= 0 && k <= n, "bad CSR nonzero count");
        previous = -1;
        for (j = 0; j < k; ++j) {
            long long col = number(core);
            long long value = number(core);
            require(col > previous && col < n && value != 0, "noncanonical core entry");
            /* col is local retained order, NOT column_labels[col]. */
            fmpz_set_si(fmpz_mat_entry(a, i, (slong)col), (slong)value);
            previous = (slong)col;
            ++nnz;
        }
    }
    {
        char tail[16];
        require(fscanf(core, "%15s", tail) != 1 && feof(core), "interrupted or trailing core data");
    }
    close_ok(core, "core CSR close failure");
    require(nnz == 11987260 && n == 15746, "actual core dimension/nonzero audit mismatch");

    fmpz_init(det);
    fmpz_init(det_b);
    fmpz_init(abs_b);
    fmpz_init(q);
    fmpz_init(remainder);
    before = clock();
    fmpz_mat_det_modular_given_divisor(det, a, d, 1);
    cpu_seconds = (double)(clock() - before) / CLOCKS_PER_SEC;
    fmpz_neg(det_b, det);
    fmpz_abs(abs_b, det_b);
    fmpz_tdiv_qr(q, remainder, abs_b, d);
    require(fmpz_is_zero(remainder), "primitive denominator does not exactly divide |detB|");
    require(fmpz_sgn(q) > 0, "zero/nonpositive exact quotient branch");
    require(fmpz_cmp_ui(q, UWORD(2097152)) < 0, "external strict Q<2^21 boundary violated");
    require(fmpz_fdiv_ui(det, (ulong)prime) == (ulong)old_core, "integer det inconsistent with existing modular receipt");
    core_residue = (ulong)fmpz_fdiv_ui(det, (ulong)prime);
    selected_residue = (ulong)fmpz_fdiv_ui(det_b, (ulong)prime);

    output = fopen(argv[6], "rb");
    require(output == NULL, "fresh receipt already exists");
    output = fopen(argv[6], "wb");
    require(output != NULL, "cannot create fresh integer receipt");
    fprintf(output, "K28_CORE_INTEGER_DET1\ncore_dimension %lld\ncore_nonzeros %lld\n", (long long)n, nnz);
    fprintf(output, "flint_version %s\nthreads %lld\nflint_threads %lld\n", FLINT_VERSION,
            requested_threads, (long long)flint_get_num_threads());
    fprintf(output, "algorithm fmpz_mat_det_modular_given_divisor_proved_1\n");
    fprintf(output, "relative_sign -1\nRELATION det_B = (-1) * det_core\n");
    fprintf(output, "literal_unit_pivots 76892\nliteral_row_additions 1418963\n");
    fprintf(output, "selected_B_row_axis original_selected_row_ids_mapped_to_A_by_row_ids\n");
    fprintf(output, "core_column_axis local_retained_order_not_original_sparse_offsets\n");
    fprintf(output, "primitive_denominator_bits %llu\n", (unsigned long long)fmpz_bits(d));
    fprintf(output, "det_core_bits %llu\n", (unsigned long long)fmpz_bits(det));
    exact_decimal_line(output, "det_core", det);
    exact_decimal_line(output, "det_selected_B", det_b);
    exact_decimal_line(output, "primitive_denominator", d);
    exact_decimal_line(output, "abs_detB_over_d_exact_null_rem", q);
    fprintf(output, "abs_detB_over_d_remainder %llu\n", (unsigned long long)fmpz_get_ui(remainder));
    fprintf(output, "exact_Q_strict_bound_status 0_lt_Q_lt_2pow21_external_boundary_satisfied\n");
    fprintf(output, "crosscheck_prime %lld\ncrosscheck_core_mod_prime %llu\ncrosscheck_detB_mod_prime %llu\n",
            prime, (unsigned long long)core_residue, (unsigned long long)selected_residue);
    fprintf(output, "crosscheck_old_modular_receipt_agrees yes\n");
    fprintf(output, "crosscheck_old_modular_receipt_is_new_computation no\n");
    fprintf(output, "cpu_seconds_det %.6f\n", cpu_seconds);
    fprintf(output, "STATUS external_exact_integer_candidate_not_kernel_certificate\n");
    fprintf(output, "NO_LEAN_CLAIM Nat.card_or_class_number_not_derived_here\n");
    require(!ferror(output) && fclose(output) == 0, "fresh receipt write/close failure");

    printf("INTEGER_CORE_DETERMINANT_RETURNED det_bits=%llu d_bits=%llu Q_bits=%llu cpu_seconds=%.6f\n",
           (unsigned long long)fmpz_bits(det), (unsigned long long)fmpz_bits(d),
           (unsigned long long)fmpz_bits(q), cpu_seconds);
    printf("INTEGER_CORE_RECEIPT %s exact_integer_software_result_only\n", argv[6]);
    fmpz_clear(remainder); fmpz_clear(q); fmpz_clear(abs_b); fmpz_clear(det_b); fmpz_clear(det);
    fmpz_clear(d); fmpz_mat_clear(a);
    free(row_labels); free(column_labels);
    return 0;
}
