// Dixon experiment on the implicit Schur of a literal row subset.
// Does not claim a global index; a successful cert is B^T X = d A[row].
#define main blocked_det_standalone_main
#include "ExactBlockedDet.cpp"
#undef main
#include <array>
#include <gmpxx.h>

using Wide = __int128_t;
using UWide = __uint128_t;
static_assert(sizeof(long) == sizeof(std::int64_t));

static Wide wide_mul(Wide x, long y) {
    Wide z;
    need(!__builtin_mul_overflow(x, Wide(y), &z), "128-bit multiply overflow in exact projection");
    return z;
}
static Wide wide_add(Wide x, Wide y) {
    Wide z;
    need(!__builtin_add_overflow(x, y, &z), "128-bit addition overflow in exact projection");
    return z;
}
static Wide wide_sub(Wide x, Wide y) {
    Wide z;
    need(!__builtin_sub_overflow(x, y, &z), "128-bit subtraction overflow in exact projection");
    return z;
}
static mpz_class big(Wide a) {
    UWide abs = a < 0 ? UWide(0) - UWide(a) : UWide(a);
    std::uint64_t w[2] = {std::uint64_t(abs), std::uint64_t(abs >> 64)};
    mpz_class b;
    mpz_import(b.get_mpz_t(), 2, -1, sizeof(w[0]), 0, 0, w);
    if (a < 0) b = -b;
    return b;
}
static int width(Wide a) {
    const UWide x = a < 0 ? UWide(0) - UWide(a) : UWide(a);
    const auto hi = std::uint64_t(x >> 64), lo = std::uint64_t(x);
    return hi ? 128 - __builtin_clzll(hi) : lo ? 64 - __builtin_clzll(lo) : 0;
}
static int balanced_wide(Wide a, const Fp& fp) { return fp.balance(std::int64_t(a % fp.p)); }

struct ExactAdd { int target, source; long factor; };
struct ExactTape {
    std::vector<ExactAdd> adds;
    std::vector<int> seeds, residual;
    std::vector<bool> removed;
    ExactTape(const char* path, int m, int n) : removed(m) {
        std::ifstream in(path);
        std::string magic;
        int mm, nn;
        need(bool(in >> magic >> mm >> nn) && magic == "K28INACTOPS1" && mm == m && nn == n, "bad exact tape header");
        std::vector<bool> columns(n);
        int source = -1, count = 0;
        for (std::string op; in >> op;) {
            int r, c;
            long v;
            if (op == "+") {
                need(bool(in >> r >> c >> v) && 0 <= r && r < m && 0 <= c && c < m && r != c && v &&
                     !removed[r] && !removed[c] && (source < 0 || source == c), "invalid exact add");
                adds.push_back({r, c, v}); source = c;
            } else if (op == "p") {
                need(bool(in >> r >> c) && 0 <= r && r < m && 0 <= c && c < n && !removed[r] &&
                     !columns[c] && (source < 0 || source == r), "invalid exact pivot");
                removed[r] = columns[c] = true; source = -1; ++count;
            } else if (op == "s") {
                need(bool(in >> c) && 0 <= c && c < n && !columns[c] && source < 0, "invalid exact seed");
                columns[c] = true; seeds.push_back(c);
            } else throw std::runtime_error("unknown exact tape tag");
        }
        need(in.eof() && source < 0 && count + int(seeds.size()) == n, "incomplete exact tape");
        std::sort(seeds.begin(), seeds.end());
        for (int i = 0; i < m; ++i) if (!removed[i]) residual.push_back(i);
    }
    void transpose(std::vector<Wide>& w) const {
        for (auto i = adds.rbegin(); i != adds.rend(); ++i) {
            const auto [t, s, factor] = *i;
            if (w[t]) w[s] = wide_sub(w[s],wide_mul(w[t],factor));
        }
    }
    void transpose(std::vector<mpz_class>& w) const {
        for (auto i = adds.rbegin(); i != adds.rend(); ++i) {
            const auto [t, s, factor] = *i;
            if (w[t] == 0) continue;
            if (factor > 0) mpz_submul_ui(w[s].get_mpz_t(), w[t].get_mpz_t(), static_cast<unsigned long>(factor));
            else mpz_addmul_ui(w[s].get_mpz_t(), w[t].get_mpz_t(), 0UL - static_cast<unsigned long>(factor));
        }
    }
};
struct SeedTerm { int row, seed; long value; };
struct ExactOp {
    int m, n, row;
    ExactTape square;
    std::vector<int> selection, position;
    std::vector<SeedTerm> terms;
    std::vector<Wide> rhs, translation;
    std::vector<Wide> work;

    ExactOp(const char* a_path, int m_, int n_, int r, const char* ids_path, const char* local_tape, const char* full_tape)
        : m(m_), n(n_), row(r), square(local_tape,n,n), selection(n), position(m,-1),
          rhs(square.seeds.size()), translation(n), work(n) {
        const ExactTape full(full_tape,m,n);
        need(square.seeds == full.seeds && !full.removed[row], "inconsistent seeds / extra row");
        need(square.residual.size() == square.seeds.size(), "wrong square residual dimension");
        std::ifstream ids(ids_path);
        std::string magic, extra;
        int mm, nn, count;
        need(bool(ids >> magic >> mm >> nn >> count) && magic == "K28ROWS1" && mm == m && nn == n && count == n,
             "bad reconstruction rows header");
        for (int j = 0, last = -1, i; j < n; ++j) {
            need(bool(ids >> i) && last < i && i < m && square.removed[j] == full.removed[i], "bad reconstruction row");
            selection[j] = i; position[i] = j; last = i;
        }
        need(!(ids >> extra) && ids.eof() && position[row] < 0, "bad reconstruction row list");
        std::vector<Wide> w(m), pivot_part(n);
        w[row] = 1;
        full.transpose(w);
        need(w[row] == 1, "extra row is modified unexpectedly");
        for (int i = 0; i < m; ++i) if (w[i] && i != row) {
            need(position[i] >= 0, "extra row expansion uses another extra row");
            translation[position[i]] = w[i];
        }
        std::vector<int> seed_index(n,-1);
        for (std::size_t j = 0; j < square.seeds.size(); ++j) seed_index[square.seeds[j]] = int(j);
        std::ifstream a(a_path);
        need(bool(a >> mm >> nn) && mm == m && nn == n, "wrong reconstruction input shape");
        for (int i = 0, k; i < m; ++i) {
            need(bool(a >> k) && 0 <= k && k <= n, "bad reconstruction width");
            for (int j = 0, c, last = -1; j < k; ++j) {
                long v;
                need(bool(a >> c >> v) && last < c && c < n && v, "bad reconstruction input");
                last = c;
                const int h = seed_index[c];
                if (w[i] != 0) {
                    Wide& dest = h < 0 ? pivot_part[c] : rhs[h];
                    dest = wide_add(dest,wide_mul(w[i],v));
                }
                if (h >= 0 && position[i] >= 0) terms.push_back({position[i],h,v});
            }
        }
        need(!(a >> extra) && a.eof(), "extra reconstruction matrix data");
        need(std::all_of(pivot_part.begin(), pivot_part.end(), [](Wide x){ return x == 0; }), "extra RHS did not eliminate exactly");
    }
    void apply(const std::vector<int>& z, std::vector<Wide>& a) {
        std::fill(work.begin(),work.end(),Wide(0));
        std::fill(a.begin(),a.end(),Wide(0));
        for (std::size_t i = 0; i < z.size(); ++i) work[square.residual[i]] = z[i];
        square.transpose(work);
        for (auto [r,c,v] : terms) a[c] = wide_add(a[c],wide_mul(work[r],v));
    }
};

static void raw_subtract(double* target, const double* source, int n, int a) {
    int i = 0;
#ifdef K28_VEC
    const __m512d v = _mm512_set1_pd(a);
    for (; i + 8 <= n; i += 8)
        _mm512_storeu_pd(target + i, _mm512_fnmadd_pd(v, _mm512_loadu_pd(source+i), _mm512_loadu_pd(target+i)));
#endif
    for (; i < n; ++i) target[i] -= a * source[i];
}

struct TransposeSolve {
    const std::vector<double>& lu;
    const std::vector<int>& permutation;
    const int n;
    const Fp& field;
    std::vector<int> inv;
    std::vector<double> w;
    TransposeSolve(const std::vector<double>& data, const std::vector<int>& p, const Fp& f)
        : lu(data), permutation(p), n(int(p.size())), field(f), inv(n), w(n) {
        for (int i = 0; i < n; ++i) inv[i] = field.inverse(int(lu[std::size_t(i)*n+i]));
    }
    void solve(const std::vector<Wide>& b, std::vector<int>& out) {
        for (int i = 0; i < n; ++i) w[i] = balanced_wide(b[i],field);
        const auto row = [&](int i){ return lu.data()+std::size_t(i)*n; };
        // If P*C=L*U, solve U^T then L^T; x=P^T*z. The tail updates
        // accumulate <=128 exact binary64 products before modular reduction.
        constexpr int block = 128;
        for (int k = 0; k < n; k += block) {
            const int e = std::min(n,k+block);
            for (int i = k; i < e; ++i) {
                const int z = field.mul(int(field.reduce(w[i])), inv[i]);
                w[i] = z;
                if (z) raw_subtract(w.data()+i+1,row(i)+i+1,e-i-1,z);
            }
            for (int i = k; i < e; ++i)
                if (w[i]) raw_subtract(w.data()+e,row(i)+e,n-e,int(w[i]));
            field.reduce_row(w.data()+e,n-e);
        }
        for (int e = n; e > 0; e -= block) {
            const int k = std::max(0,e-block);
            for (int i = e-1; i >= k; --i) {
                const int z = int(field.reduce(w[i]));
                w[i] = z;
                if (z) raw_subtract(w.data()+k,row(i)+k,i-k,z);
            }
            for (int i = e-1; i >= k; --i)
                if (w[i]) raw_subtract(w.data(),row(i),k,int(w[i]));
            field.reduce_row(w.data(),k);
        }
        for (int i = 0; i < n; ++i) out[permutation[i]] = int(w[i]);
    }
};

static mpz_class gcd(const mpz_class& a, const mpz_class& b) {
    mpz_class g; mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t()); return g;
}
static bool column_reconstruct(const mpz_class& s, const mpz_class& modulus, const mpz_class& bound, mpz_class& d) {
    mpz_class a = modulus, b = s % modulus, a_den = 0, b_den = 1;
    if (b < 0) b += modulus;
    while (b > bound) {
        mpz_class q = a / b;
        mpz_class t = a - q*b;
        mpz_class td = a_den - q*b_den;
        a = std::move(b); b = std::move(t);
        a_den = std::move(b_den); b_den = std::move(td);
    }
    d = abs(b_den);
    return d > 0 && d <= bound && gcd(b,d) == 1 && gcd(d,modulus) == 1;
}

static bool verify_original(const char* matrix, const ExactOp& op, const std::vector<mpz_class>& x, const mpz_class& d) {
    std::ifstream a(matrix);
    int m,n;
    need(bool(a >> m >> n) && m == op.m && n == op.n, "bad original verification header");
    std::vector<std::vector<std::pair<int,long>>> column(n);
    for (int i = 0, k; i < m; ++i) {
        need(bool(a >> k) && 0 <= k && k <= n, "bad original verification row");
        const int j = op.position[i];
        for (int t = 0, c, prev = -1; t < k; ++t) {
            long w;
            need(bool(a >> c >> w) && prev < c && c < n && w, "bad original verification entry");
            prev = c;
            if (i == op.row || j >= 0) column[c].emplace_back(j,w);
        }
    }
    std::string extra;
    need(!(a >> extra) && a.eof(), "extra original verification data");
    mpz_class sum;
    for (const auto& col : column) {
        sum = 0;
        for (auto [j,w] : col) {
            const mpz_class& weight = j < 0 ? d : x[j];
            const bool subtract = (w < 0) != (j < 0);
            const auto magnitude = w < 0 ? 0UL-static_cast<unsigned long>(w) : static_cast<unsigned long>(w);
            if (subtract) mpz_submul_ui(sum.get_mpz_t(),weight.get_mpz_t(),magnitude);
            else mpz_addmul_ui(sum.get_mpz_t(),weight.get_mpz_t(),magnitude);
        }
        if (sum != 0) return false;
    }
    return true;
}

struct Candidate {
    mpz_class d;
    std::vector<mpz_class> y;
};
static bool try_reconstruct(const std::vector<mpz_class>& residues, const mpz_class& modulus, Candidate& candidate) {
    const auto start = Clock::now();
    mpz_class bound = (modulus - 1) / 2;
    mpz_sqrt(bound.get_mpz_t(),bound.get_mpz_t());
    mpz_class d = 1, co;
    int probed = 0;
    for (const auto& s : residues) {
        if (!column_reconstruct(s,modulus,bound,co)) {
            std::cout << "no_reconstruction probe=" << probed << " reason=no_bounded_candidate seconds=" << seconds(start) << '\n';
            return false;
        }
        mpz_lcm(d.get_mpz_t(),d.get_mpz_t(),co.get_mpz_t());
        if (d > bound) {
            std::cout << "no_reconstruction probe=" << probed << " reason=incompatible_denominators seconds=" << seconds(start) << '\n';
            return false;
        }
        ++probed;
        if (probed >= 32) break;
    }
    const mpz_class half = modulus / 2;
    std::vector<mpz_class> y(residues.size());
    for (std::size_t j = 0; j < residues.size(); ++j) {
        mpz_class v = (residues[j] * d) % modulus;
        if (v < 0) v += modulus;
        if (v > half) v -= modulus;
        if (abs(v) > bound) {
            std::cout << "no_reconstruction probe=" << j << " reason=inconsistent_residues seconds=" << seconds(start) << '\n';
            return false;
        }
        y[j] = std::move(v);
    }
    candidate = {std::move(d), std::move(y)};
    return true;
}

// The final checker uses exact arbitrary integers and all ORIGINAL columns.
// Tapes merely decompress the candidate numerator; no modular claims suffice.
static void check_original_candidate(const char* matrix, const ExactOp& op, Candidate& cand, bool normalize) {
    const auto start = Clock::now();
    need(cand.d > 0 && cand.y.size() == op.square.residual.size(), "wrong row-order witness dimensions");
    std::vector<mpz_class> x(op.n);
    for (std::size_t j = 0; j < cand.y.size(); ++j) x[op.square.residual[j]] = cand.y[j];
    op.square.transpose(x);
    for (int j = 0; j < op.n; ++j) if (op.translation[j]) x[j] -= cand.d*big(op.translation[j]);
    mpz_class g = cand.d;
    for (const auto& y : x) { g = gcd(g,y); if (g == 1) break; }
    if (g > 1 && normalize) {
        for (auto& y : cand.y) { need(y % g == 0, "nonexact certificate normalization"); y /= g; }
        for (auto& y : x) y /= g;
        cand.d /= g;
    } else need(g == 1, "certificate is not a primitive least denominator");
    need(verify_original(matrix,op,x,cand.d), "candidate fails exact equality at original columns");
    std::cout << "EXACT_ORIGINAL_ROW_ORDER row=" << op.row << " denominator_bits=" << mpz_sizeinbase(cand.d.get_mpz_t(),2)
              << " seconds=" << seconds(start) << '\n';
}

static void save_candidate(const char* path, const ExactOp& op, const Candidate& cand) {
    { std::ifstream old(path); need(!old.good(),"refusing to overwrite certificate"); }
    std::ofstream out(path);
    need(bool(out), "cannot open certificate output");
    out << "K28ROWORDER2 " << op.m << ' ' << op.n << ' ' << op.row << ' ' << cand.y.size() << '\n' << std::hex << cand.d << '\n';
    for (const auto& y : cand.y) out << y << '\n';
    out.close(); need(bool(out), "cannot finish certificate output");
}

static void replay_candidate(const char* matrix, const char* ids, const char* subset_ops, const char* global_ops, const char* path) {
    std::ifstream a(matrix), in(path);
    int m,n,mm,nn,r,f;
    std::string magic, extra;
    need(bool(a >> m >> n) && 0 < n && n < m && m <= 200'000, "bad row-order input header");
    need(bool(in >> magic >> mm >> nn >> r >> f) && magic == "K28ROWORDER2" && mm == m && nn == n &&
         0 <= r && r < m && 0 <= f && f <= n, "bad row-order certificate header");
    ExactOp op(matrix,m,n,r,ids,subset_ops,global_ops);
    need(f == int(op.square.residual.size()), "wrong residual size in certificate");
    Candidate cert;
    cert.y.resize(f);
    need(bool(in >> std::hex >> cert.d), "bad row-order denominator");
    for (auto& y : cert.y) need(bool(in >> y), "truncated/invalid row-order coefficients");
    need(!(in >> extra) && in.eof(), "extra row-order certificate data");
    check_original_candidate(matrix,op,cert,false);
}

int main(int argc,char** argv) try {
    if (argc == 7 && std::string(argv[1]) == "--verify") {
        replay_candidate(argv[2],argv[3],argv[4],argv[5],argv[6]);
        return 0;
    }
    need(argc == 10,"usage: dixon MATRIX PRIME PANEL ROW_IDS SUBSET_OPS FULL_OPS EXTRA_ROW STEPS CERT_OUT");
    need(std::fesetround(FE_TONEAREST) == 0,"cannot set binary64 mode");
    const Fp fp(arg_int(argv[2]));
    const int b = arg_int(argv[3]), row = arg_int(argv[7]), steps = arg_int(argv[8]);
    need(is_prime(fp.p) && 1 <= b && b <= 256 && 1 <= steps && steps <= 10000,"bad Dixon arguments");
    std::ifstream a(argv[1]);
    int m,n;
    need(bool(a >> m >> n) && 0 < n && n < m && m <= 200'000 && 0 <= row && row < m,"bad Dixon matrix shape/extra row");
    std::cout << std::unitbuf;
    const auto setup = Clock::now();
    ExactOp op(argv[1],m,n,row,argv[4],argv[5],argv[6]);
    auto schur = literal_minor(a,m,n,argv[4],argv[5],fp,112);
    const int f = schur.n;
    need(f > 0 && f == int(op.rhs.size()), "bad Dixon Schur size");
    std::vector<int> digit(f), perm;
    std::vector<Wide> delta(f), remainder = op.rhs;
    for (int i = 0; i < f; ++i) digit[i] = fp.balance(std::int64_t(i+1)*(i+19));
    op.apply(digit,delta);
    std::vector<std::int64_t> comparison(f);
    for (int i = 0; i < f; ++i)
        for (int c = 0; c < f; ++c) comparison[c] += std::int64_t(schur.a[std::size_t(i)*f+c])*digit[i];
    for (int c = 0; c < f; ++c)
        need(fp.balance(comparison[c]) == balanced_wide(delta[c],fp),"integer operator disagrees with modular Schur");
    const int d = determinant(schur.a,f,fp,b,&perm);
    need(d != 0,"choose a nonzero determinant prime");
    TransposeSolve solve(schur.a,perm,fp);
    std::cout << "DIXON_SETUP seconds=" << seconds(setup) << " rhs_max_bits=";
    int rhs_max_bits = 0;
    for (auto v : op.rhs) rhs_max_bits = std::max(rhs_max_bits,width(v));
    std::cout << rhs_max_bits << '\n';
    double solve_sec=0.0, proj_sec=0.0, accumulate_sec=0.0;
    int long_delta=0;
    mpz_class modulus = 1;
    std::vector<mpz_class> accum(f);
    for (int step = 1; step <= steps; ++step) {
        auto phase = Clock::now();
        solve.solve(remainder,digit);
        solve_sec += seconds(phase);
        phase = Clock::now();
        op.apply(digit,delta);
        for (int c = 0; c < f; ++c) {
            long_delta = std::max(long_delta,width(delta[c]));
            const Wide v = wide_sub(remainder[c],delta[c]);
            need(v % fp.p == 0,"Dixon lift not exactly divisible by p");
            remainder[c] = v / fp.p;
        }
        proj_sec += seconds(phase);
        phase = Clock::now();
        for (int i = 0; i < f; ++i) {
            if (digit[i] > 0) mpz_addmul_ui(accum[i].get_mpz_t(),modulus.get_mpz_t(),digit[i]);
            if (digit[i] < 0) mpz_submul_ui(accum[i].get_mpz_t(),modulus.get_mpz_t(),-digit[i]);
        }
        modulus *= fp.p;
        accumulate_sec += seconds(phase);
        if (step % 32 == 0 || step == steps) {
            std::cout << "DIXON_LIFT steps=" << step << " modulus_bits=" << mpz_sizeinbase(modulus.get_mpz_t(),2)
                      << " max_projection_bits=" << long_delta << " solve_seconds=" << solve_sec
                      << " project_seconds=" << proj_sec << " accumulate_seconds=" << accumulate_sec << '\n';
            Candidate cand;
            if (try_reconstruct(accum,modulus,cand)) {
                std::vector<double>().swap(schur.a);
                std::vector<mpz_class>().swap(accum);
                check_original_candidate(argv[1],op,cand,true);
                save_candidate(argv[9],op,cand);
                return 0;
            }
        }
    }
    std::cout << "FINISHED_BOUNDED_LIFT_NO_CERTIFICATE\n";
    return 0;
} catch (const std::exception& error) {
    std::cerr << "error: " << error.what() << '\n';
    return 1;
}
