/* Exact scalar arithmetic on an already evaluated K28 integer minor.
 *
 * This is NOT a determinant algorithm. It extracts the complete determinant
 * and denominator decimals, computes Q using FLINT fmpz_tdiv_qr, and tests
 * det_B + D*Q = 0. The reported sign comes from the scalar, not the receipt's
 * RELATION/STATUS fields. WitnessArithmetic.py independently multiplies D*Q.
 * No Q or status field is a calculation input. No bare marker is success.
 *
 * Output is a four-line raw arithmetic payload. A report is created
 * only by ScalarReplay.py after process exit 0 and the independent check pass.
 *
 * Build: clang -O2 -std=c11 ScalarArithmetic.c -I FLINT_INCLUDE FLINT.lib -o scalar.exe
 * Run:   scalar.exe INTEGER_RECEIPT PRIMITIVE_PAYLOAD [CORE_DECIMAL_TEXT]
 * Optional CORE_DECIMAL_TEXT is the root's two-line det_core/bits excerpt.
 * Its complete original decimal allows a direct scalar comparison; decimal
 * equality is not a second determinant algorithm.
 */
#if defined(_WIN32) && !defined(_CRT_SECURE_NO_WARNINGS)
#define _CRT_SECURE_NO_WARNINGS
#endif
#include <flint.h>
#if defined(_WIN32)
static_assert(sizeof(long) == 4 && sizeof(ulong) == 8 && sizeof(slong) == 8,
              "Windows FLINT 3.6.0 ABI: unsigned long is 64 bit, long is not slong");
#endif
#include <fmpz.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void require(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "K28_SCALAR_ARITHMETIC_ERROR %s\n", message);
        exit(1);
    }
}

static char *text_field(const char *path, const char *wanted)
{
    FILE *file = fopen(path, "rb");
    char line[16384], tag[128], value[16000], extra[4];
    int found = 0;
    char *answer = NULL;
    int last_tag_was_det = 0;
    require(file != NULL, "cannot open scalar source");
    require(fgets(line, sizeof(line), file) != NULL &&
            strcmp(line, "K28_CORE_INTEGER_DET1\n") == 0, "wrong integer payload schema");
    while (fgets(line, sizeof(line), file) != NULL) {
        require(strchr(line, '\n') != NULL || feof(file), "interrupted or overlong source line");
        int field_count = sscanf(line, "%127s %15999s %3s", tag, value, extra);
        require(field_count == 2 || strcmp(line, "RELATION det_B = (-1) * det_core\n") == 0 ||
                (field_count > 2 && (strncmp(line, "exact_Q_strict_bound_status ", strlen("exact_Q_strict_bound_status ")) == 0 ||
                                     strncmp(line, "NO_LEAN_CLAIM ", 14) == 0)),
                "noncanonical integer source line");
        if (strcmp(tag, wanted) == 0)
            last_tag_was_det = -1;
        else if (strcmp(tag, "primitive_denominator") == 0 && last_tag_was_det == -1)
            last_tag_was_det = 1;
        else if (last_tag_was_det < 0 && strcmp(tag, wanted) != 0)
            last_tag_was_det = 0;
        if (strcmp(tag, wanted) == 0) {
            require(!found, "duplicate requested scalar");
            answer = (char *)malloc(strlen(value) + 1);
            require(answer != NULL, "scalar allocation failure");
            strcpy(answer, value);
            found = 1;
        }
    }
    require(found && feof(file) && last_tag_was_det == 1,
            "det/scalar field order or boundary mismatch");
    require(fclose(file) == 0, "scalar source close failure");
    return answer;
}

static char *primitive_denominator(const char *path)
{
    FILE *file = fopen(path, "rb");
    char line[16384], value[16000], extra[4];
    char *answer;
    require(file != NULL, "cannot open primitive scalar source");
    require(fgets(line, sizeof(line), file) && strcmp(line, "K28PRIMITIVE1\n") == 0,
            "wrong primitive schema");
    require(fgets(line, sizeof(line), file) && strcmp(line, "selected_rows 92638\n") == 0,
            "wrong primitive selected dimension");
    require(fgets(line, sizeof(line), file) && strcmp(line, "excluded_row 4\n") == 0,
            "wrong primitive excluded row");
    require(fgets(line, sizeof(line), file) && line[strlen(line) - 1] == '\n' &&
            sscanf(line, "denominator %15999s %3s", value, extra) == 1,
            "malformed primitive denominator");
    /* Only this fourth line is extracted by C. The Python checker consumes all
       78,261 coefficients, Bezout terms, and actual matrix original columns. */
    require(fclose(file) == 0, "primitive scalar close failure");
    answer = (char *)malloc(strlen(value) + 1);
    require(answer != NULL, "denominator allocation failure");
    strcpy(answer, value);
    return answer;
}

static void set_decimal(fmpz_t value, char *text, const char *label)
{
    size_t start = text[0] == '-' ? 1 : 0;
    size_t pos;
    require(text[start] != '\0' && (text[start] != '0' || text[start + 1] == '\0') &&
            (start == 0 || text[1] != '0'), label);
    for (pos = start; text[pos] != '\0'; ++pos)
        require(text[pos] >= '0' && text[pos] <= '9', label);
    require(fmpz_set_str(value, text, 10) == 0, label);
    free(text);
}

static void copy_core_decimal(const char *path, fmpz_t core)
{
    /* Root's scalar-check excerpt: complete decimal line + bit-count annotation.
       No receipt status or RELATION field is accepted. Its digits are compared
       with the scalar det below; this does not claim a determinant rerun. */
    FILE *source = fopen(path, "rb");
    char line[16384], value[16000], extra[4];
    unsigned long long reported_bits = 0;
    char *answer;
    require(source != NULL && fgets(line, sizeof(line), source) != NULL &&
            sscanf(line, "det_core %15999s %3s", value, extra) == 1,
            "bad root original core decimal");
    require(fgets(line, sizeof(line), source) != NULL &&
            sscanf(line, "det_core_bits %llu %3s", &reported_bits, extra) == 1,
            "bad root original core bits");
    require(fgets(line, sizeof(line), source) == NULL && feof(source),
            "unexpected text following root core decimal");
    require(fgets(line, sizeof(line), source) == NULL && feof(source) &&
            fclose(source) == 0, "unexpected text or close error after root core decimal");
    answer = _strdup(value);
    require(answer != NULL, "core scalar allocation failure");
    set_decimal(core, answer, "bad core decimal");
    require(fmpz_bits(core) == reported_bits, "root core bit annotation differs");
}

int main(int argc, char **argv)
{
    fmpz_t det, divisor, quotient, remainder, product, sum, negative_det, core;
    char *det_text, *divisor_text, *quotient_text;
    require(argc == 3 || argc == 4,
            "usage: ScalarArithmetic INTEGER_RECEIPT PRIMITIVE_PAYLOAD [CORE_DECIMAL_TEXT]");
    fmpz_init(det);
    fmpz_init(divisor);
    fmpz_init(quotient);
    fmpz_init(remainder);
    fmpz_init(product);
    fmpz_init(sum);
    fmpz_init(negative_det);
    set_decimal(det, text_field(argv[1], "det_selected_B"), "bad exact selected determinant");
    set_decimal(divisor, primitive_denominator(argv[2]), "bad primitive denominator");
    require(fmpz_sgn(det) < 0 && fmpz_sgn(divisor) > 0, "unexpected sign or nonpositive divisor");
    fmpz_tdiv_qr(quotient, remainder, det, divisor);
    require(fmpz_sgn(quotient) < 0 && fmpz_is_zero(remainder), "nonexact scalar division");
    fmpz_neg(quotient, quotient);
    fmpz_mul(product, divisor, quotient);
    fmpz_add(sum, det, product);
    require(fmpz_is_zero(sum), "det_B + D*Q is not zero");
    fmpz_neg(negative_det, det);
    if (argc == 4) {
        fmpz_init(core);
        copy_core_decimal(argv[3], core);
        require(fmpz_sgn(core) > 0 && fmpz_cmp(core, negative_det) == 0,
                "det_B does not equal negative original core");
        fmpz_clear(core);
    }
    det_text = fmpz_get_str(NULL, 10, det);
    divisor_text = fmpz_get_str(NULL, 10, divisor);
    quotient_text = fmpz_get_str(NULL, 10, quotient);
    require(det_text != NULL && divisor_text != NULL && quotient_text != NULL,
            "scalar serialization failure");
    printf("DET_B %s\nD %s\nQ %s\nEXACT_PRODUCT=DET_B_PLUS_Q_TIMES_D_ZERO\n",
           det_text, divisor_text, quotient_text);
    require(!ferror(stdout), "stdout serialization failure");
    flint_free(det_text);
    flint_free(divisor_text);
    flint_free(quotient_text);
    fmpz_clear(negative_det);
    fmpz_clear(sum);
    fmpz_clear(product);
    fmpz_clear(remainder);
    fmpz_clear(quotient);
    fmpz_clear(divisor);
    fmpz_clear(det);
    return fflush(stdout) == 0 ? 0 : 1;
}
