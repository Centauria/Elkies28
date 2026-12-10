// Select or recheck an explicit maximal minor with v2(det) = kernel size t.
// Build with C++17 and M4RI. Regenerate the operation tape using exact
// SparseUnitReduce MATRIX --inactivate 1 --replay TRACE --ops OPS.
//
// Let N be the 0/1 lift of the supplied mod-2 kernel. Pick t seeded columns
// J so N[J,:] is nonsingular mod 2. Replacing B[:,J] by B*N multiplies
// det(B) by an odd integer; dividing those columns by 2 removes 2^t.
// Here B denotes a square original row subset containing all pivot rows.
// The recorded row operations on B (omit unused targets) leave a unit
// triangular block in the pivot columns. Thus rank of the f x f Schur core
// of the divided matrix modulo 2 proves v2(det B) = t. No odd determinant
// value or odd-primary saturation follows from this test alone.
#include "InactivationTape.hpp"
#include <m4ri/m4ri.h>

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <string>
#include <tuple>
#include <vector>

using k28::need;
using k28::Tape;
using Mask = std::uint32_t;
using Int = std::int64_t;
using Wide = __int128_t;
using Norm = __uint128_t;
using Mat = std::unique_ptr<mzd_t, decltype(&mzd_free)>;
using Perm = std::unique_ptr<mzp_t, decltype(&mzp_free)>;

static std::pair<int, std::vector<Mask>> read_kernel(std::istream& in, int m, int n) {
    std::string magic;
    int mm, nn, hint, t, ignored;
    need(bool(in >> magic >> mm >> nn >> hint >> t) && magic == "K28GF2FRAME1" && mm == m && nn == n &&
         0 <= hint && hint <= n && 0 < t && t < 32 && t <= n, "bad kernel frame header");
    for (int i = 0; i < hint; ++i) need(bool(in >> ignored >> ignored), "missing pivot hint");
    need(bool(in >> hint) && 0 <= hint && hint <= m, "bad residual hint count");
    for (int i = 0; i < hint; ++i) need(bool(in >> ignored), "missing residual hint");
    for (int i = 0; i < t; ++i) need(bool(in >> ignored), "missing selector hint");
    std::vector<Mask> masks(n);
    for (Mask& k : masks) need(bool(in >> k) && k < (Mask(1) << t), "invalid kernel mask");
    need(!(in >> magic) && in.eof(), "trailing kernel frame data");
    return {t, std::move(masks)};
}

static std::vector<bool> read_rows(std::istream& in, int m, int n, const Tape& tape) {
    std::string magic;
    int mm, nn, len;
    need(bool(in >> magic >> mm >> nn >> len) && magic == "K28ROWS1" && mm == m && nn == n && len == n,
         "bad maximal minor header");
    std::vector<bool> chosen(m);
    for (int k = 0, prev = -1; k < n; ++k) {
        int r;
        need(bool(in >> r) && prev < r && r < m, "invalid or unsorted selected row");
        chosen[r] = true;
        prev = r;
    }
    need(!(in >> magic) && in.eof(), "trailing maximal minor data");
    for (int r = 0; r < m; ++r) need(!tape.pivot_rows[r] || chosen[r], "missing pivot row in minor");
    return chosen;
}

int main(int argc, char** argv) try {
    need(argc == 6, "usage: dyadic-minor MATRIX REGENERATED_OPS KERNEL_FRAME --select|--replay ROW_IDS");
    const std::string mode = argv[4];
    const bool select = mode == "--select";
    need(select || mode == "--replay", "need --select or --replay");
    std::ifstream matrix(argv[1]), ops(argv[2]), frame(argv[3]);
    int m, n;
    need(bool(matrix >> m >> n) && 0 < n && n <= m, "invalid matrix header");
    const Tape tape(ops, m, n);
    const auto [t, masks] = read_kernel(frame, m, n);
    const int f = int(tape.seeds.size());
    need(t <= f, "too few seed columns for kernel frame");
    std::vector<Mask> basis(t);
    std::vector<int> col(n, -1);
    int selected = 0, kept = 0;
    for (int c : tape.seeds) {
        Mask a = masks[c];
        for (int j = 0; a && j < t; ++j) if (a & (Mask(1) << j)) {
            if (basis[j]) a ^= basis[j];
            else {
                basis[j] = a;
                ++selected;
                break;
            }
        }
        if (a == 0) col[c] = kept++;
    }
    need(selected == t && kept == f - t, "kernel frame not independent on seed columns");
    std::vector<bool> chosen;
    if (!select) {
        std::ifstream ids(argv[5]);
        chosen = read_rows(ids, m, n, tape);
    }
    Mat a(mzd_init(m, f), mzd_free);
    std::vector<Norm> squared(m);
    std::vector<int> width(m), residual;
    for (int r = 0; r < m; ++r) {
        int k, prev = -1;
        need(bool(matrix >> k) && 0 <= k && k <= n, "bad matrix row");
        width[r] = k;
        Mask low = 0, high = 0;
        for (int h = 0; h < k; ++h) {
            int c;
            Int x;
            need(bool(matrix >> c >> x) && prev < c && c < n && x != 0, "bad sparse entry");
            prev = c;
            if (select) need(!__builtin_add_overflow(squared[r], Norm(Wide(x)*x), &squared[r]),
                             "squared norm overflow");
            // low+2*high are t packed counters for (A*N) mod 4.
            unsigned digit = static_cast<unsigned>(x) & 3U;
            if (digit & 1U) {
                if (col[c] >= 0) mzd_write_bit(a.get(), r, col[c], 1);
                high ^= low & masks[c];
                low ^= masks[c];
            }
            if (digit & 2U) high ^= masks[c];
        }
        need(low == 0, "supplied columns are not a kernel frame mod 2");
        for (int j = 0; j < t; ++j)
            mzd_write_bit(a.get(), r, kept + j, (high >> j) & 1U);
        if (!tape.pivot_rows[r] && (select || chosen[r])) residual.push_back(r);
    }
    std::string extra;
    need(!(matrix >> extra) && matrix.eof(), "trailing sparse matrix data");
    for (auto [r, p, factor] : tape.adds)
        if (factor % 2 && (select || chosen[r])) mzd_row_add(a.get(), p, r);
    if (select) std::sort(residual.begin(), residual.end(), [&](int r, int s) {
        return std::tie(squared[r], width[r], r) < std::tie(squared[s], width[s], s);
    });
    const int rows = int(residual.size());
    need(rows >= f && (select || rows == f), "wrong number of residual rows");
    Mat core(mzd_init(rows, f), mzd_free);
    for (int k = 0; k < rows; ++k) mzd_copy_row(core.get(), k, a.get(), residual[k]);
    a.reset();
    if (select) {
        Perm p(mzp_init(rows), mzp_free), q(mzp_init(f), mzp_free);
        need(mzd_pluq(core.get(), p.get(), q.get(), 0) == f, "no full-rank minor for this tape and frame");
        for (int i = 0; i < f; ++i) {
            need(i <= p->values[i] && p->values[i] < rows, "invalid PLUQ row permutation");
            std::swap(residual[i], residual[p->values[i]]);
        }
        chosen = tape.pivot_rows;
        for (int i = 0; i < f; ++i) chosen[residual[i]] = true;
        need(std::count(chosen.begin(), chosen.end(), true) == n, "bad selected row count");
        std::ofstream ids(argv[5]);
        need(bool(ids), "cannot open selected-row output");
        ids << "K28ROWS1 " << m << ' ' << n << ' ' << n << '\n';
        for (int r = 0; r < m; ++r) if (chosen[r]) ids << r << '\n';
        ids.close();
        need(bool(ids), "cannot write selected-row output");
        std::cout << "candidate_rows=" << n << " residual_rank=" << f << " check_with=--replay\n";
    } else {
        need(mzd_echelonize_m4ri(core.get(), 0, 0) == f, "specified maximal minor fails v2 check");
        std::cout << "DYADIC_MINOR_VALID selected_rows=" << n << " residual_rank=" << f << " det_v2=" << t << '\n';
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
}
