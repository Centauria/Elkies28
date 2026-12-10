// Candidate producer only. Replay the signed modular identities independently.
#include <m4ri/m4ri.h>

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = uint32_t;
using Row = std::vector<std::pair<int, int>>;
using Mat = std::unique_ptr<mzd_t, decltype(&mzd_free)>;
using Perm = std::unique_ptr<mzp_t, decltype(&mzp_free)>;

static void need(bool ok, const char *msg) {
    if (!ok) throw std::runtime_error(msg);
}

struct Frame {
    int m, n, t;
    std::vector<int> pr, pc, residual, free, priority;
    std::vector<Mask> kernel, half;
    std::vector<Row> a;

    Frame(std::istream &matrix, std::istream &hints) {
        std::string magic;
        int np, rcount, mm, nn;
        need(bool(hints >> magic >> m >> n >> np >> t) && magic == "K28GF2FRAME1" &&
             m > 0 && n > 0 && 0 <= np && np < std::min(m, n) && 0 < t && t < 32,
             "bad GF2 frame header");
        need(bool(matrix >> mm >> nn) && m == mm && n == nn, "matrix/frame mismatch");
        priority.assign(n, np);
        std::vector<bool> used(m);
        for (int i = 0, r, c; i < np; ++i) {
            need(bool(hints >> r >> c) && 0 <= r && r < m && 0 <= c && c < n &&
                 !used[r] && priority[c] == np, "bad pivot index");
            used[r] = true;
            priority[c] = i;
            pr.push_back(r);
            pc.push_back(c);
        }
        need(bool(hints >> rcount) && 0 <= rcount && rcount <= m - np, "bad residual count");
        for (int i = 0, r; i < rcount; ++i) {
            need(bool(hints >> r) && 0 <= r && r < m && !used[r], "bad residual row");
            residual.push_back(r);
            used[r] = true;
        }
        free.resize(t);
        std::vector<bool> selected(n);
        for (int &c : free) {
            need(bool(hints >> c) && 0 <= c && c < n && !selected[c], "bad target column");
            selected[c] = true;
        }
        kernel.resize(n);
        for (Mask &v : kernel) need(bool(hints >> v) && v < (Mask(1) << t), "bad right mask");
        need(!(hints >> magic), "extra GF2 frame input");
        a.resize(m);
        half.resize(m);
        for (int r = 0, k; r < m; ++r) {
            need(bool(matrix >> k) && 0 <= k && k <= n, "bad sparse row count");
            for (int h = 0, j = -1, v; h < k; ++h) {
                int prev = j;
                need(bool(matrix >> j >> v) && prev < j && j < n && v != 0, "bad sparse entry");
                a[r].emplace_back(j, v);
            }
            // Add t independent two-bit counters. The result is (A*N)/2 mod 2.
            Mask lo = 0, hi = 0;
            for (auto [j, v] : a[r]) {
                const unsigned int digit = static_cast<unsigned int>(v) & 3U;
                if (digit & 1U) {
                    hi ^= lo & kernel[j];
                    lo ^= kernel[j];
                }
                if (digit & 2U) hi ^= kernel[j];
            }
            need(lo == 0, "not a mod-two kernel frame");
            half[r] = hi;
        }
        need(!(matrix >> magic), "extra sparse matrix input");
        for (int i = 0; i < np; ++i) {
            int lead = np;
            for (auto [c, v] : a[pr[i]]) if (v % 2) lead = std::min(lead, priority[c]);
            need(lead == i, "nontriangular parity pivot");
        }
    }
};

// Solve transposed A (or transposed [A | A*N/2]) in F2.  Eliminate all
// prechecked triangular pivot variables before dense PLUQ; factorize only the
// small Schur core on the selected nonpivot variables.
class Solver {
    const Frame &f;
    const bool augment;
    const int h;
    std::vector<int> extra, eq;
    Mat core{nullptr, mzd_free};
    Perm pl{nullptr, mzp_free}, pc{nullptr, mzp_free};
    int rank;

    template<class Fn> void column(int r, Fn use) const {
        for (auto [j, v] : f.a[r]) if (v % 2) use(j);
        if (augment) for (int b = 0; b < f.t; ++b)
            if ((f.half[r] >> b) & 1U) use(f.n + b);
    }

public:
    Solver(const Frame &frame, const std::vector<int> &extra_, bool aug)
        : f(frame), augment(aug), h(f.n + (augment ? f.t : 0)), extra(extra_) {
        for (int i = 0; i < h; ++i)
            if (i >= f.n || f.priority[i] == int(f.pr.size())) eq.push_back(i);
        Mat temp(mzd_init(h, int(extra.size())), mzd_free);
        for (int k = 0; k < int(extra.size()); ++k)
            column(extra[k], [&](int j) { mzd_write_bit(temp.get(), j, k, 1); });
        for (size_t i = 0; i < f.pr.size(); ++i)
            column(f.pr[i], [&](int j) {
                if (j != f.pc[i]) mzd_row_add(temp.get(), f.pc[i], j);
            });
        core.reset(mzd_init(int(eq.size()), int(extra.size())));
        for (int i = 0; i < int(eq.size()); ++i) mzd_copy_row(core.get(), i, temp.get(), eq[i]);
        temp.reset();
        pl.reset(mzp_init(core->nrows));
        pc.reset(mzp_init(core->ncols));
        rank = int(mzd_pluq(core.get(), pl.get(), pc.get(), 0));
        std::cerr << "GF2 eliminated=" << f.pr.size() << " residual=" << eq.size() << "x"
                  << extra.size() << " rank=" << rank << " augment=" << augment << '\n';
    }

    std::vector<Mask> solve(const std::vector<Mask> &target) const {
        auto rhs = target;
        for (size_t i = 0; i < f.pr.size(); ++i) {
            Mask w = rhs[f.pc[i]];
            if (w) column(f.pr[i], [&](int j) { rhs[j] ^= w; });
        }
        Mat b(mzd_init(std::max(core->nrows, core->ncols), f.t), mzd_free);
        for (int i = 0; i < int(eq.size()); ++i)
            for (int k = 0; k < f.t; ++k) mzd_write_bit(b.get(), i, k, (rhs[eq[i]] >> k) & 1U);
        need(mzd_pluq_solve_left(core.get(), rank, pl.get(), pc.get(), b.get(), 0, 1) == 0,
             "GF2 target not solvable using selected rows");
        rhs = target;
        std::vector<Mask> out(f.m);
        for (int i = 0; i < int(extra.size()); ++i) {
            for (int k = 0; k < f.t; ++k) out[extra[i]] |= Mask(mzd_read_bit(b.get(), i, k)) << k;
            if (out[extra[i]]) column(extra[i], [&](int j) { rhs[j] ^= out[extra[i]]; });
        }
        for (size_t i = 0; i < f.pr.size(); ++i) {
            Mask w = rhs[f.pc[i]];
            out[f.pr[i]] = w;
            if (w) column(f.pr[i], [&](int j) { rhs[j] ^= w; });
        }
        need(std::all_of(rhs.begin(), rhs.end(), [](Mask x) { return x == 0; }), "bad GF2 solution");
        return out;
    }
};

int main(int argc, char **argv) try {
    need(argc == 5, "usage: ProduceModFour MATRIX FRAME EXTRA OUT");
    int count = std::stoi(argv[3]);
    need(count >= 0, "negative extra-row budget");
    std::ifstream matrix(argv[1]), frame(argv[2]);
    Frame f(matrix, frame);
    std::vector<int> extra = f.residual;
    std::vector<bool> used(f.m);
    for (int r : f.pr) used[r] = true;
    for (int r : extra) used[r] = true;
    std::vector<int> pool;
    for (int r = 0; r < f.m; ++r) if (!used[r]) pool.push_back(r);
    std::sort(pool.begin(), pool.end(), [](int x, int y) {
        return uint32_t(x) * 2654435761U < uint32_t(y) * 2654435761U;
    });
    extra.insert(extra.end(), pool.begin(), pool.begin() + std::min(count, int(pool.size())));
    need(!extra.empty(), "no nonpivot variables");
    std::vector<Mask> target(f.n + f.t);
    for (int lane = 0; lane < f.t; ++lane)
        for (int b = 0; b < f.t; ++b)
            if ((f.kernel[f.free[lane]] >> b) & 1U) target[f.n + b] |= Mask(1) << lane;
    std::vector<Mask> lo = Solver(f, extra, true).solve(target);
    target.assign(f.n, 0);
    for (int i = 0; i < f.t; ++i) target[f.free[i]] = Mask(1) << i;
    std::vector<Mask> parity(f.n);
    for (int r = 0; r < f.m; ++r) if (lo[r]) for (auto [j, v] : f.a[r]) {
        const unsigned int digit = static_cast<unsigned int>(v) & 3U;
        if (digit & 1U) {
            target[j] ^= parity[j] & lo[r];
            parity[j] ^= lo[r];
        }
        if (digit & 2U) target[j] ^= lo[r];
    }
    need(std::all_of(parity.begin(), parity.end(), [](Mask x) { return x == 0; }), "bad parity lift");
    std::vector<Mask> hi = Solver(f, extra, false).solve(target);
    std::ofstream out(argv[4]);
    out << "K28MOD4 1 " << f.m << ' ' << f.n << ' ' << f.t << '\n';
    for (int c : f.free) out << c << ' ';
    out << '\n';
    for (int r = 0; r < f.m; ++r) out << lo[r] << ' ' << hi[r] << '\n';
    need(bool(out), "failed to write modular certificate");
    return 0;
} catch (const std::exception &e) {
    std::cerr << "ERROR: " << e.what() << '\n';
    return 1;
}
