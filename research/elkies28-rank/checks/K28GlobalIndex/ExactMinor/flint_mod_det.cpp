/* Verified installed FLINT 3.6.0 nmod C ABI. Avoid only the unused scalar
   nmod.h/ulong_extras.h includes that trigger Clang-MSVC intrinsic issues. */
#include <flint.h>
#include <nmod_mat.h>
static_assert(sizeof(long) == 4 && sizeof(ulong) == 8 && sizeof(slong) == 8
              && sizeof(nmod_t) == 24 && sizeof(nmod_mat_t) == 56,
              "unexpected Windows FLINT ABI");
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <time.h>

typedef unsigned char byte;
static void require(int b, const char* s) { if (!b) { fprintf(stderr, "MOD_DET_ERROR %s\n", s); exit(1); } }
static void close_ok(FILE* f, const char* s) { require(f && fclose(f) == 0, s); }
static FILE* reader(const char* s) { FILE* f = fopen(s, "rb"); require(f != NULL, "cannot open input"); return f; }
static void token(FILE* f, char* buf) { require(fscanf(f, "%63s", buf) == 1, "missing or overlong input token"); }
static long long num(FILE* f) {
    char b[64], *e;
    token(f, b); errno = 0;
    long long x = strtoll(b, &e, 10);
    require(!errno && *e == '\0' && e != b, "bad or overflowing integer token");
    return x;
}
/* File readers reject overlong and overflowing tokens; no unparsed modular input. */
static int is_prime(ulong p) {
    ulong q;
    if (p < 3 || p % 2 == 0) return 0;
    for (q = 3; q <= p / q; q += 2) if (p % q == 0) return 0;
    return 1;
}
static int permutation_parity(const slong* p, slong n, int* valid) {
    byte* seen = (byte*)calloc((size_t)n, 1);
    slong i, j;
    int odd = 0;
    require(seen != NULL, "cannot allocate permutation witness");
    for (i = 0; i < n; ++i) if (!seen[i]) {
        j = i;
        do {
            if (j < 0 || j >= n || seen[j]) { *valid = 0; free(seen); return 0; }
            seen[j] = 1; j = p[j];
            if (j != i) odd = !odd;
        } while (j != i);
    }
    free(seen); *valid = 1; return odd;
}
static void map_sign_fields(FILE* f, int expected_sign) {
    char line[512], tag[64], extra[64];
    int sign, saw_unit = 0, saw_cofactor = 0, saw_output = 0, saw_total = 0;
    while (fgets(line, sizeof line, f)) {
        require(strchr(line, '\n') != NULL || feof(f), "overlong core.index field line");
        if (strncmp(line, "pivot_unit_sign ", 16) && strncmp(line, "active_label_cofactor_sign ", 27)
            && strncmp(line, "core_output_row_permutation_sign ", 33)
            && strncmp(line, "selected_to_core_det_sign ", 25)) continue;
        require(sscanf(line, "%63s %d %63s", tag, &sign, extra) == 2
                && (sign == 1 || sign == -1), "invalid selected/core sign line");
        if (!strcmp(tag, "pivot_unit_sign")) { require(!saw_unit, "duplicate unit sign"); saw_unit = sign; }
        else if (!strcmp(tag, "active_label_cofactor_sign")) { require(!saw_cofactor, "duplicate cofactor sign"); saw_cofactor = sign; }
        else if (!strcmp(tag, "core_output_row_permutation_sign")) { require(!saw_output, "duplicate output sign"); saw_output = sign; }
        else if (!strcmp(tag, "selected_to_core_det_sign")) { require(!saw_total, "duplicate total sign"); saw_total = sign; }
    }
    require(feof(f) && saw_unit && saw_cofactor && saw_output == 1 && saw_total,
            "missing sign audit fields");
    require(saw_unit * saw_cofactor * saw_output == expected_sign && saw_total == expected_sign,
            "sign audit product or caller mismatch");
}

int main(int argc, char** argv) {
    FILE *h, *f, *receipt;
    char tag[64], tail[64];
    slong n, nc, *columns = NULL, *perm = NULL;
    ulong p, builtin, recalculated = 1, selected;
    int threads, relative_sign, valid, odd;
    const char* algorithm;
    long long rows_nnz = 0;
    slong i, j, rank;
    clock_t start;
    double det_seconds, lu_seconds;
    nmod_mat_t a, b;
    nmod_t mod;
    require(argc == 8 || argc == 9,
            "usage: flint-mod-det CORE core.map COREMAP PRIME THREADS RELATIVE_SIGN RECEIPT [algorithm]");
    {
        char* end;
        unsigned long long input_prime;
        long input_threads;
        errno = 0; input_prime = strtoull(argv[4], &end, 10);
        require(!errno && *end == '\0' && end != argv[4] && argv[4][0] != '-'
                && input_prime > 2097152 && input_prime < 2147483648ULL, "need odd prime in (2^21,2^31)");
        p = (ulong)input_prime;
        require(is_prime(p), "prime argument is composite");
        errno = 0; input_threads = strtol(argv[5], &end, 10);
        require(!errno && *end == '\0' && (input_threads == 1 || input_threads == 2), "thread budget must be 1 or 2");
        threads = (int)input_threads;
        require(!strcmp(argv[6], "1") || !strcmp(argv[6], "-1"), "relative sign must be +1 or -1");
        relative_sign = atoi(argv[6]);
    }
    algorithm = argc == 9 ? argv[8] : "delayed";
    require(!strcmp(algorithm,"classical") || !strcmp(algorithm,"delayed") || !strcmp(algorithm,"recursive"),
            "unknown independent LU algorithm");

    h = reader(argv[1]);
    n = (slong)num(h); nc = (slong)num(h);
    require(n > 0 && n == nc, "expected nonempty square core CSR");
    f = reader(argv[2]);
    require((slong)num(f) == n && (slong)num(f) == n, "core.map dimensions differ from core");
    columns = (slong*)malloc((size_t)n * sizeof(slong));
    perm = (slong*)malloc((size_t)n * sizeof(slong));
    require(columns != NULL && perm != NULL, "cannot allocate column map or LU permutation");
    {
        slong previous = -1;
        for (i = 0; i < n; ++i) {
            long long r = num(f);
            require(r > previous && r < 92638, "noncanonical physical selected row label");
            perm[i] = (slong)r;
            previous = (slong)r;
        }
        for (i = 0; i < n; ++i) {
            columns[i] = (slong)num(f);
            require(columns[i] > (i ? columns[i-1] : -1) && columns[i] < 92638,
                    "noncanonical retained selected column label");
        }
        require(fscanf(f, "%63s", tail) != 1, "trailing core.map token");
        require(feof(f), "interrupted core.map read");
        close_ok(f, "core.map close error");
    }
    f = reader(argv[3]);
    token(f, tag);
    require(!strcmp(tag, "K28SELECTEDCORE1") && (slong)num(f) == n && (slong)num(f) == n,
            "invalid labelled core dimensions");
    token(f, tag); require(!strcmp(tag, "original_selected_row_ids"), "missing selected row labels");
    for (i = 0; i < n; ++i) {
        long long r = num(f);
        /* Actual public engine does not permute physical rows. Require the
           annotated selected-row labels to agree with public core.map's labels. */
        require(r == (long long)perm[i] && 0 <= r && r < 92638,
                "selected-row label disagrees with physical core.map label");
    }
    token(f, tag); require(!strcmp(tag, "original_retained_column_ids"), "wrong selected-row terminator");
    for (i = 0; i < n; ++i) require((slong)num(f) == columns[i], "column map mismatch");
    map_sign_fields(f, relative_sign);
    close_ok(f, "labelled core.map close error");

    flint_set_num_threads(threads);
    require(flint_get_num_threads() == threads, "FLINT thread limit not honored");
    nmod_mat_init(a, n, n, p);
    /* All matrix storage is FLINT-owned. */    mod = a[0].mod;
    require(mod.n == p && a[0].r == n && a[0].c == n && a[0].stride == n,
            "installed FLINT storage/modulus ABI mismatch");
    /* Never rely on the contents of an uninitialized sparse input allocation. */
    memset(a[0].entries, 0, sizeof(ulong) * (size_t)n * (size_t)n);
    for (i = 0; i < n; ++i) {
        slong k = (slong)num(h), last = -1;
        require(0 <= k && k <= n, "bad core CSR width");
        for (j = 0; j < k; ++j) {
            long long value;
            slong c;
            c = (slong)num(h); value = num(h);
            require(c > last && c < n && value != 0, "noncanonical core entry");
            last = c;
            slong residue = value % (slong)p;
            if (residue < 0) residue += (slong)p;
            /* c is the local retained-order column written in core.sparse.
               columns[c] is its original B label, NOT a dense-array offset.
               The cofactor relation has already accounted for original-label
               ranks; using columns[c] here would corrupt adjacent CSR rows. */
            nmod_mat_entry(a, i, c) = (ulong)residue;
            ++rows_nnz;
        }
    }
    require(fscanf(h, "%63s", tail) != 1 && feof(h), "trailing or interrupted core CSR");
    close_ok(h, "core CSR close error");
    nmod_mat_init_set(b, a);
    start = clock(); builtin = nmod_mat_det(a);
    det_seconds = (double)(clock() - start) / CLOCKS_PER_SEC;
    start = clock();
    rank = !strcmp(algorithm,"classical") ? nmod_mat_lu_classical(perm, b, 0)
         : !strcmp(algorithm,"delayed") ? nmod_mat_lu_classical_delayed(perm, b, 0)
         : nmod_mat_lu_recursive(perm, b, 0);
    lu_seconds = (double)(clock() - start) / CLOCKS_PER_SEC;
    if (rank == n) {
        for (i = 0; i < n; ++i) {
            ulong x = nmod_mat_entry(b, i, i);
            require(x != 0, "zero diagonal after full-rank FLINT LU");
            require(x < p, "noncanonical diagonal residue");
            /* Both factors are < p < 2^31, hence their product is < 2^62. */
            recalculated = (recalculated * x) % p;
        }
        odd = permutation_parity(perm, n, &valid);
        require(valid, "invalid permutation returned by independent LU");
        if (odd && recalculated) recalculated = p - recalculated;
    } else recalculated = 0;
    require(builtin == recalculated, "builtin determinant disagrees with permutation/diagonal LU");
    require(builtin < p, "noncanonical FLINT determinant residue");
    selected = relative_sign < 0 && builtin ? p - builtin : builtin;
    receipt = fopen(argv[7], "rb"); require(receipt == NULL, "receipt already exists; use a fresh name");
    receipt = fopen(argv[7], "wb"); require(receipt != NULL, "cannot create modular receipt");
    fprintf(receipt, "K28_SELECTED_MODDET1\nprime %llu\nthreads %d\nflint_threads %d\nflint_version %s\n"
            "core_dimension %lld\noriginal_matrix_nonzeros %lld\n"
            "algorithm nmod_mat_det_plus_%s_lu\ncore_det_mod_prime %llu\n"
            "independent_lu_det_mod_prime %llu\nrelative_sign %d\nselected_det_mod_prime %llu\n"
            "rank_mod_prime %lld\ncpu_seconds_builtin %.6f\ncpu_seconds_lu %.6f\n"
            "STATUS %s\n", (unsigned long long)p, threads, flint_get_num_threads(), FLINT_VERSION,
            (long long)n, rows_nnz, algorithm, (unsigned long long)builtin,
            (unsigned long long)recalculated, relative_sign, (unsigned long long)selected,
            (long long)rank, det_seconds, lu_seconds,
            builtin ? "exact_modular_nonzero_candidate_only_no_integer_determinant"
                    : "exact_modular_zero_unusable_for_quotient_branch");
    close_ok(receipt, "receipt write error");
    printf("MOD_DET_RECEIPT p=%llu n=%lld nnz=%lld det_core=%llu det_selected=%llu rank=%lld threads=%d"
           " builtin_cpu_seconds=%.6f independent_lu_cpu_seconds=%.6f\n",
           (unsigned long long)p,(long long)n,rows_nnz,(unsigned long long)builtin,
           (unsigned long long)selected,(long long)rank,threads,det_seconds,lu_seconds);
    nmod_mat_clear(b); nmod_mat_clear(a);
    free(columns); free(perm);
    return builtin ? 0 : 3;
}
