// Experiment: literal maximal-minor determinant modulo a checked prime p <= 2^20.
// Dependency: a conventional (non-approximating) BLAS dgemm implementation.
// OpenBLAS' classical GEMM is used with balanced INTEGER entries in binary64.
#include <algorithm>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <cblas.h>
#if defined(__AVX512F__) && !defined(K28_NO_AVX512)
#define K28_VEC 1
#include <immintrin.h>
#endif

using Clock = std::chrono::steady_clock;
using Entry = std::pair<int, int>;
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53);

static void need(bool yes, const char* what) { if (!yes) throw std::runtime_error(what); }
static double seconds(Clock::time_point t) { return std::chrono::duration<double>(Clock::now() - t).count(); }
static bool is_prime(int p) {
    if (p < 3 || p > (1 << 20) || p % 2 == 0) return false;
    for (int q = 3; q * q <= p; q += 2) if (p % q == 0) return false;
    return true;
}
static int arg_int(const char* s) {
    std::size_t len = 0;
    const int v = std::stoi(s, &len);
    need(s[len] == '\0', "invalid integer argument");
    return v;
}
static int parity(const std::vector<int>& perm) {
    int sign = 1;
    std::vector<bool> done(perm.size());
    for (std::size_t i = 0; i < perm.size(); ++i) if (!done[i]) {
        int j = perm[i];
        while (j != int(i)) {
            need(0 <= j && j < int(perm.size()) && !done[j], "invalid permutation");
            done[j] = true; j = perm[j]; sign = -sign;
        }
        done[i] = true;
    }
    return sign;
}

struct Fp {
    const int p, h;
    const double recip;
    explicit Fp(int prime): p(prime), h(prime / 2), recip(1.0 / prime) {}
    int balance(std::int64_t v) const {
        v %= p;
        if (v > h) v -= p;
        if (v < -h) v += p;
        return int(v);
    }
    int mul(int a, int b) const { return balance(std::int64_t(a) * b); }
    int inverse(int a) const {
        need(a != 0, "zero divisor");
        int out = 1;
        for (int e = p - 2; e; e >>= 1, a = mul(a, a)) if (e & 1) out = mul(out, a);
        return out;
    }
    // For input |x| <= 256*h*h+h, the approximate quotient differs from
    // x/p by < 1e-7. Rounding it can be off by one versus the desired integer;
    // the two exact residual corrections make the result independent of this.
    double reduce(double x) const {
        x -= std::nearbyint(x * recip) * p;
        if (x > h) x -= p;
        if (x < -h) x += p;
        return x;
    }
#ifdef K28_VEC
    __m512d reduce(__m512d x) const {
        const __m512d pm = _mm512_set1_pd(p), half = _mm512_set1_pd(h);
        const __m512d q = _mm512_roundscale_pd(x * _mm512_set1_pd(recip), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
        x = _mm512_fnmadd_pd(q, pm, x);
        x = _mm512_mask_sub_pd(x, _mm512_cmp_pd_mask(x, half, _CMP_GT_OQ), x, pm);
        return _mm512_mask_add_pd(x, _mm512_cmp_pd_mask(x, -half, _CMP_LT_OQ), x, pm);
    }
#endif
    void reduce_row(double* target, int n) const {
        int k = 0;
#ifdef K28_VEC
        for (; k + 8 <= n; k += 8) _mm512_storeu_pd(target + k, reduce(_mm512_loadu_pd(target + k)));
#endif
        for (; k < n; ++k) target[k] = reduce(target[k]);
    }
    void subtract(double* target, const double* source, int n, int m) const {
        int k = 0;
#ifdef K28_VEC
        const __m512d factor = _mm512_set1_pd(m);
        for (; k + 8 <= n; k += 8) {
            const auto x = _mm512_fnmadd_pd(factor, _mm512_loadu_pd(source + k), _mm512_loadu_pd(target + k));
            _mm512_storeu_pd(target + k, reduce(x));
        }
#endif
        for (; k < n; ++k) target[k] = reduce(target[k] - m * source[k]);
    }
};

static std::size_t size_square(int n) {
    need(n >= 0 && std::uint64_t(n)*n <= 110'000'000, "square double matrix exceeds 880MB cap");
    return std::size_t(n)*n;
}

static int determinant(std::vector<double>& a, int n, const Fp& field, int block, std::vector<int>* permutation = nullptr) {
    if (permutation) { permutation->resize(n); std::iota(permutation->begin(), permutation->end(), 0); }
    int d = 1;
    if (n == 0) return d;
    auto row = [&](int i) { return a.data() + std::size_t(i)*n; };
    double panel_seconds = 0.0, gemm_seconds = 0.0, balance_seconds = 0.0;
    for (int k = 0; k < n; k += block) {
        const int e = std::min(k + block, n), tail = n - e;
        auto phase = Clock::now();
        for (int j = k; j < e; ++j) {
            int p = j;
            while (p < n && row(p)[j] == 0) ++p;
            if (p == n) {
                std::cout << "singular column=" << j << '\n';
                return 0;
            }
            if (p != j) {
                std::swap_ranges(row(j), row(j) + n, row(p));
                if (permutation) std::swap((*permutation)[j], (*permutation)[p]);
                d = -d;
            }
            double* const pivot = row(j);
            const int value = int(pivot[j]), inv = field.inverse(value);
            d = field.mul(d, value);
            for (int i = j + 1; i < n; ++i) {
                double* const target = row(i);
                const int f = field.mul(int(target[j]), inv);
                target[j] = f;
                if (f) field.subtract(target + j + 1, pivot + j + 1, e - j - 1, f);
            }
        }
        for (int j = k; tail && j < e; ++j) {
            const double* const pivot = row(j) + e;
            for (int i = j + 1; i < e; ++i) {
                double* const target = row(i);
                const int f = int(target[j]);
                if (f) field.subtract(target + e, pivot, tail, f);
            }
        }
        panel_seconds += seconds(phase);
        if (tail) {
            phase = Clock::now();
            // The product has e-k<=256 terms with magnitude <=h*h.
            // Even summing all magnitudes and |old C| gives <2^47. Products,
            // partial sums, and -1/1 scaling are EXACT as IEEE binary64.
            cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, tail, tail, e-k, -1.0,
                        row(e) + k, n, row(k) + e, n, 1.0, row(e) + e, n);
            gemm_seconds += seconds(phase);
            phase = Clock::now();
            for (int i = e; i < n; ++i) field.reduce_row(row(i) + e, tail);
            balance_seconds += seconds(phase);
        }
    }
    std::cout << "panel_seconds=" << panel_seconds << " gemm_seconds=" << gemm_seconds
              << " balance_seconds=" << balance_seconds << '\n';
    return d;
}

struct Step { int r, c; int v; bool pivot; };
struct Residual { std::vector<double> a; int n; int sign; };

static Residual literal_minor(std::istream& a, int m, int n, const char* ids_path, const char* tape_path,
                              const Fp& field, int slab_width) {
    const auto begin = Clock::now();
    std::ifstream ids(ids_path), tape(tape_path);
    int mm, nn, count;
    std::string magic, extra;
    need(bool(ids >> magic >> mm >> nn >> count) && magic == "K28ROWS1" && mm == m && nn == n && count == n,
         "bad selected row header");
    std::vector<int> chosen(m,-1);
    for (int i = 0, prev = -1, r; i < n; ++i) {
        need(bool(ids >> r) && prev < r && r < m, "bad selected row");
        chosen[r] = i; prev = r;
    }
    need(!(ids >> extra) && ids.eof(), "trailing selected row data");
    need(bool(tape >> magic >> mm >> nn) && magic == "K28INACTOPS1" && mm == n && nn == n, "bad tape header");
    std::vector<Step> plan;
    std::vector<bool> is_seed(n);
    std::vector<int> seeds;
    for (std::string op; tape >> op;) {
        int r, c;
        if (op == "s") {
            need(bool(tape >> c) && 0 <= c && c < n && !is_seed[c], "bad seed");
            seeds.push_back(c); is_seed[c] = true;
        } else if (op == "+") {
            long long v;
            need(bool(tape >> r >> c >> v) && 0 <= r && r < n && 0 <= c && c < n && r != c, "bad row addition");
            plan.push_back({r, c, field.balance(v), false});
        } else if (op == "p") {
            need(bool(tape >> r >> c) && 0 <= r && r < n && 0 <= c && c < n, "bad pivot");
            plan.push_back({r, c, 0, true});
        } else throw std::runtime_error("bad tape operation");
    }
    need(tape.eof(), "bad tape stream");
    std::sort(seeds.begin(), seeds.end());
    const int f = int(seeds.size());
    const auto dense_size = size_square(f);
    std::vector<int> sindex(n,-1), degree(n);
    for (int j = 0; j < f; ++j) sindex[seeds[j]] = j;
    std::vector<std::vector<Entry>> sparse(n), seeded(f);
    for (int r = 0, k; r < m; ++r) {
        need(bool(a >> k) && 0 <= k && k <= n, "bad row width");
        for (int j = 0, c, prev = -1; j < k; ++j) {
            long long v;
            need(bool(a >> c >> v) && prev < c && c < n && v, "bad signed entry");
            prev = c;
            if (chosen[r] < 0) continue;
            const int x = field.balance(v);
            if (!x) continue;
            if (!is_seed[c]) { sparse[chosen[r]].emplace_back(c, x); ++degree[c]; }
            else seeded[sindex[c]].emplace_back(chosen[r], x);
        }
    }
    need(!(a >> extra) && a.eof(), "trailing matrix data");
    std::cout << "load_seconds=" << seconds(begin) << '\n';
    const auto validating = Clock::now();
    std::vector<bool> used_row(n), used_col(n);
    std::vector<int> row_perm, col_perm, residual;
    std::vector<Entry> tmp;
    struct Add { int to, from, factor; };
    std::vector<Add> adds;
    int sign = 1;
    for (auto [r, c, v, pivot] : plan) {
        need(!used_row[r], "step on removed row");
        auto& target = sparse[r];
        if (pivot) {
            need(!used_col[c] && !is_seed[c] && degree[c] == 1, "pivot column not isolated");
            const auto e = std::lower_bound(target.begin(), target.end(), Entry{c, -field.h});
            need(e != target.end() && e->first == c, "missing pivot entry");
            sign = field.mul(sign, e->second);
            row_perm.push_back(r); col_perm.push_back(c);
            for (auto [j, x] : target) --degree[j];
            std::vector<Entry>().swap(target);
            used_row[r] = used_col[c] = true;
        } else {
            need(!used_row[c], "source row removed");
            if (!v) continue;
            adds.push_back({r, c, v});
            const auto& source = sparse[c];
            tmp.clear();
            for (std::size_t i = 0, j = 0; i < target.size() || j < source.size();) {
                if (j == source.size() || (i < target.size() && target[i].first < source[j].first))
                    tmp.push_back(target[i++]);
                else if (i == target.size() || source[j].first < target[i].first) {
                    tmp.emplace_back(source[j].first, field.mul(-v, source[j].second));
                    ++degree[source[j++].first];
                } else {
                    const int x = field.balance(target[i].second - std::int64_t(v)*source[j].second);
                    if (x) tmp.emplace_back(target[i].first, x);
                    else --degree[target[i].first];
                    ++i; ++j;
                }
            }
            target.swap(tmp);
        }
    }
    need(int(row_perm.size()) == n-f, "incomplete pivot steps");
    for (int r = 0; r < n; ++r) if (!used_row[r]) residual.push_back(r);
    row_perm.insert(row_perm.end(), residual.begin(), residual.end());
    col_perm.insert(col_perm.end(), seeds.begin(), seeds.end());
    sign *= parity(row_perm)*parity(col_perm);
    std::cout << "validate_seconds=" << seconds(validating) << " sparse_pivots=" << n-f << " adds=" << adds.size() << '\n';
    const auto projecting = Clock::now();
    std::vector<double> dense(dense_size);
    std::vector<double> slab(std::size_t(n)*std::min(f,slab_width));
    for (int j = 0; j < f; j += slab_width) {
        const int w = std::min(slab_width, f-j);
        std::fill_n(slab.data(), std::size_t(n)*w, 0.0);
        for (int k = 0; k < w; ++k) for (auto [r, v] : seeded[j+k]) slab[std::size_t(r)*w+k] = v;
        for (auto [r, from, v] : adds) field.subtract(slab.data()+std::size_t(r)*w, slab.data()+std::size_t(from)*w, w, v);
        for (int i = 0; i < f; ++i) std::copy_n(slab.data()+std::size_t(residual[i])*w, w, dense.data()+std::size_t(i)*f+j);
    }
    std::cout << "project_seconds=" << seconds(projecting) << " residual_dim=" << f << '\n';
    return {std::move(dense),f,sign};
}

static Residual square(std::istream& a, int m, int n, const Fp& field) {
    need(m == n, "not a square matrix");
    std::vector<double> x(size_square(n));
    for (int r = 0, k; r < m; ++r) {
        need(bool(a >> k) && 0 <= k && k <= n, "bad square row width");
        for (int j = 0, c, prev = -1; j < k; ++j) {
            long long v;
            need(bool(a >> c >> v) && prev < c && c < n && v, "bad square entry");
            prev = c; x[std::size_t(r)*n+c] = field.balance(v);
        }
    }
    std::string extra;
    need(!(a >> extra) && a.eof(), "trailing square matrix data");
    return {std::move(x),n,1};
}

int main(int argc, char** argv) try {
    need(argc == 4 || argc == 7, "usage: exact-blocked-det MATRIX PRIME PANEL [LITERAL_ROW_IDS RESTRICTED_OPS SLAB_WIDTH]");
    need(std::fesetround(FE_TONEAREST) == 0, "cannot select nearest-even binary64 mode");
    const int p = arg_int(argv[2]), panel = arg_int(argv[3]);
    need(is_prime(p) && 1 <= panel && panel <= 256, "invalid prime or panel width");
    const Fp field(p);
    int slab = argc == 7 ? arg_int(argv[6]) : 0;
    need(argc == 4 || (1 <= slab && slab <= 160), "invalid slab width");
    auto timer = Clock::now();
    std::ifstream a(argv[1]);
    int m,n;
    need(bool(a >> m >> n) && 0 < n && n <= m && m <= 200'000, "bad sparse matrix header");
    auto residual = argc == 4 ? square(a,m,n,field) : literal_minor(a,m,n,argv[4],argv[5],field,slab);
    const auto start_lu = Clock::now();
    int d = field.mul(residual.sign, determinant(residual.a, residual.n, field, panel));
    if (d < 0) d += p;
    std::cout << "EXACT_BLOCKED_DET prime=" << p << " n=" << n << " residual_dim=" << residual.n
              << " det=" << d << " lu_seconds=" << seconds(start_lu) << " total_seconds=" << seconds(timer) << '\n';
    return 0;
} catch (const std::exception& error) {
    std::cerr << "error: " << error.what() << '\n';
    return 1;
}
