// Check det mod 3 of a literal sorted row subset of a signed sparse matrix.
// This checker needs only a row list and an optional elimination-plan layout.
// It validates each proposed pivot on ALL active nonseed entries modulo 3,
// computes the Schur entries independently, and finishes by exact Gaussian
// elimination. It does not trust supplied pivot values or rank statements.
// Build: c++ -O3 -std=c++17 -march=native VerifyTernaryMinor.cpp -o verify-f3
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#ifdef __AVX512F__
#include <immintrin.h>
#endif

static void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
static int mod3(long long a) {
    int b = int(a % 3);
    return b < 0 ? b + 3 : b;
}
static int parity(const std::vector<int>& permutation) {
    std::vector<bool> seen(permutation.size());
    int sign = 1;
    for (std::size_t i = 0; i < permutation.size(); ++i) if (!seen[i]) {
        int j = permutation[i];
        while (j != int(i)) {
            require(0 <= j && j < int(permutation.size()) && !seen[j], "invalid permutation");
            seen[j] = true;
            sign = -sign;
            j = permutation[j];
        }
        seen[i] = true;
    }
    return sign;
}

// A valid ternary number is in one of the two disjoint planes or neither.
constexpr int Bits = 512;
struct alignas(64) Pair { std::uint64_t one[8], two[8]; };
static int at(const Pair* row, int j) {
    const Pair& block = row[j / Bits];
    const int k = (j / 64) % 8, s = j % 64;
    return int((block.one[k] >> s) & 1) + 2 * int((block.two[k] >> s) & 1);
}
static void set_nonzero(Pair* row, int j, int x) {
    Pair& b = row[j / Bits];
    const int k = (j / 64) % 8;
    if (x == 1) b.one[k] |= UINT64_C(1) << (j % 64);
    if (x == 2) b.two[k] |= UINT64_C(1) << (j % 64);
}
template <bool negative>
static void add(Pair* left, const Pair* right, int first, int last) {
    for (int j = first; j < last; ++j) {
        const auto* a = negative ? right[j].two : right[j].one;
        const auto* b = negative ? right[j].one : right[j].two;
#ifdef __AVX512F__
        const auto u = _mm512_load_si512(left[j].one), v = _mm512_load_si512(left[j].two);
        const auto a1 = _mm512_load_si512(a), b1 = _mm512_load_si512(b);
        const auto d = u ^ a1, e = v ^ b1;
        _mm512_store_si512(left[j].one, (d & ~e) ^ (v & b1));
        _mm512_store_si512(left[j].two, (e & ~d) ^ (u & a1));
#else
        for (int h = 0; h < 8; ++h) {
            const auto u = left[j].one[h], v = left[j].two[h];
            const auto d = u ^ a[h], e = v ^ b[h];
            left[j].one[h] = (d & ~e) ^ (v & b[h]);
            left[j].two[h] = (e & ~d) ^ (u & a[h]);
        }
#endif
    }
}

struct Action { char op; int i, j, v; };
using Entry = std::pair<int, int>;

int main(int argc, char** argv) try {
    require(argc == 4, "usage: verify-f3 SIGNED_MATRIX SORTED_ROW_IDS SUBSET_OPS");
    std::ifstream a(argv[1]), ids(argv[2]), tape(argv[3]);
    int m, n, mm, nn, sz;
    std::string magic, extra;
    require(bool(a >> m >> n) && 0 < n && n <= m, "bad sparse matrix header");
    require(bool(ids >> magic >> mm >> nn >> sz) && magic == "K28ROWS1" && mm == m && nn == n && sz == n,
            "bad row list header");
    std::vector<int> selected(m, -1);
    for (int i = 0, prev = -1, r; i < n; ++i) {
        require(bool(ids >> r) && prev < r && r < m, "bad selected row");
        selected[r] = i;
        prev = r;
    }
    require(!(ids >> extra) && ids.eof(), "extra selected row data");
    require(bool(tape >> magic >> mm >> nn) && magic == "K28INACTOPS1" && mm == n && nn == n,
            "bad subset tape header");
    std::vector<Action> actions;
    std::vector<int> seeds;
    std::vector<bool> is_seed(n);
    for (std::string tag; tape >> tag;) {
        int i, j;
        if (tag == "s") {
            require(bool(tape >> j) && 0 <= j && j < n && !is_seed[j], "bad seed");
            seeds.push_back(j);
            is_seed[j] = true;
        } else if (tag == "+") {
            long long v;
            require(bool(tape >> i >> j >> v) && 0 <= i && i < n && 0 <= j && j < n && i != j,
                    "bad elimination row addition");
            actions.push_back({'+', i, j, mod3(v)});
        } else if (tag == "p") {
            require(bool(tape >> i >> j) && 0 <= i && i < n && 0 <= j && j < n, "bad pivot coordinate");
            actions.push_back({'p', i, j, 0});
        } else throw std::runtime_error("invalid tape tag");
    }
    require(tape.eof(), "invalid tape stream");
    std::sort(seeds.begin(), seeds.end());
    const int f = int(seeds.size()), stride = f / Bits + (f % Bits != 0);
    require(std::size_t(n) * stride <= 3'000'000, "dense-check allocation exceeds limit");
    std::vector<int> col(n, -1), degree(n);
    for (int j = 0; j < f; ++j) col[seeds[j]] = j;
    std::vector<std::vector<Entry>> sparse(n);
    std::vector<Pair> dense(std::size_t(n) * stride);
    auto bits = [&](int r) { return dense.data() + std::size_t(r) * stride; };
    for (int r = 0, width; r < m; ++r) {
        require(bool(a >> width) && 0 <= width && width <= n, "bad sparse row width");
        for (int h = 0, j, prev = -1; h < width; ++h) {
            long long v;
            require(bool(a >> j >> v) && prev < j && j < n && v, "bad sparse entry");
            prev = j;
            const int i = selected[r], x = mod3(v);
            if (i < 0 || x == 0) continue;
            if (col[j] < 0) { sparse[i].emplace_back(j, x); ++degree[j]; }
            else set_nonzero(bits(i), col[j], x);
        }
    }
    require(!(a >> extra) && a.eof(), "trailing matrix data");
    std::vector<bool> dead_row(n), dead_col(n);
    std::vector<int> row_order, col_order;
    std::vector<Entry> scratch;
    int sign = 1;
    for (auto [op, i, j, v] : actions) {
        require(!dead_row[i], "operation on removed row");
        auto& target = sparse[i];
        if (op == 'p') {
            require(!is_seed[j] && !dead_col[j] && degree[j] == 1, "pivot column not isolated");
            const auto it = std::lower_bound(target.begin(), target.end(), Entry{j, 0});
            require(it != target.end() && it->first == j, "missing nonzero pivot");
            if (it->second == 2) sign = -sign;
            for (auto [c, x] : target) --degree[c];
            std::vector<Entry>().swap(target);
            dead_row[i] = dead_col[j] = true;
            row_order.push_back(i); col_order.push_back(j);
        } else {
            require(!dead_row[j], "operation uses removed row");
            if (v == 0) continue;
            const auto& source = sparse[j];
            scratch.clear();
            for (std::size_t p = 0, q = 0; p < target.size() || q < source.size();) {
                if (q == source.size() || (p < target.size() && target[p].first < source[q].first))
                    scratch.push_back(target[p++]);
                else if (p == target.size() || source[q].first < target[p].first) {
                    scratch.emplace_back(source[q].first, (6 - v * source[q].second) % 3);
                    ++degree[source[q++].first];
                } else {
                    int x = (target[p].second + 6 - v * source[q].second) % 3;
                    if (x) scratch.emplace_back(target[p].first, x);
                    else --degree[target[p].first];
                    ++p; ++q;
                }
            }
            target.swap(scratch);
            if (f && v == 1) add<true>(bits(i), bits(j), 0, stride);
            if (f && v == 2) add<false>(bits(i), bits(j), 0, stride);
        }
    }
    require(int(row_order.size()) == n - f, "missing unit pivots");
    std::vector<int> residual;
    for (int i = 0; i < n; ++i) if (!dead_row[i]) residual.push_back(i);
    row_order.insert(row_order.end(), residual.begin(), residual.end());
    col_order.insert(col_order.end(), seeds.begin(), seeds.end());
    sign *= parity(row_order) * parity(col_order);
    // Standard forward elimination, with a scalar/dense exact trit operation.
    // The row bitplanes stay scattered, so swaps require only exchanging IDs.
    for (int c = 0; c < f; ++c) {
        int k = c;
        while (k < f && at(bits(residual[k]), c) == 0) ++k;
        require(k < f, "specified minor is singular mod 3");
        if (k != c) { sign = -sign; std::swap(residual[k], residual[c]); }
        const Pair* pivot = bits(residual[c]);
        const int coef = at(pivot, c);
        if (coef == 2) sign = -sign;
        for (int j = c + 1; j < f; ++j) {
            Pair* dest = bits(residual[j]);
            const int fct = (coef * at(dest, c)) % 3;
            if (fct == 1) add<true>(dest, pivot, c / Bits, stride);
            if (fct == 2) add<false>(dest, pivot, c / Bits, stride);
        }
    }
    std::cout << "LITERAL_GF3_MINOR_NONSINGULAR source_rows=" << m << " n=" << n
              << " sparse_pivots=" << n - f << " dense_pivots=" << f << " det_mod3=" << (sign > 0 ? 1 : 2)
              << "\n";
    return 0;
} catch (const std::exception& error) {
    std::cerr << "error: " << error.what() << '\n';
    return 1;
}
