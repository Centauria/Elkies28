// Independent, GMP-only verification of a compact primitive row relation.
// g++ -O3 -std=c++17 VerifyRowOrder.cpp -lgmpxx -lgmp -o verify-row-order
// verify-row-order SIGNED_A SORTED_B_ROWS GLOBAL_ROW_OP_HINTS CERTIFICATE
// No modular arithmetic or determinant solver executes in this checker.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>

static void require(bool ok,const char* what) { if (!ok) throw std::runtime_error(what); }
struct Add { int dst,src; long factor; };
struct Edge { int row; long value; };

int main(int argc,char** argv) try {
    require(argc == 5,"usage: verify-row-order SIGNED_A SORTED_B_ROWS GLOBAL_ROW_OP_HINTS CERTIFICATE");
    std::ifstream a(argv[1]), selected(argv[2]), tape(argv[3]), cert(argv[4]);
    int m,n,mm,nn,k,row,f;
    std::string magic, extra;
    require(bool(a >> m >> n) && 0 < n && n < m && m <= 200000,"bad signed A dimensions");
    require(bool(selected >> magic >> mm >> nn >> k) && magic == "K28ROWS1" && mm == m && nn == n && k == n,
            "bad minor row-list header");
    std::vector<int> rows(n);
    std::vector<bool> chosen(m);
    for (int i = 0, prev = -1; i < n; ++i) {
        require(bool(selected >> rows[i]) && prev < rows[i] && rows[i] < m,"bad selected row ID");
        chosen[prev = rows[i]] = true;
    }
    require(!(selected >> extra) && selected.eof(),"trailing selected IDs");
    require(bool(cert >> magic >> mm >> nn >> row >> f) && magic == "K28ROWORDER2" && mm == m && nn == n &&
            0 <= row && row < m && !chosen[row] && 0 <= f && f <= n,"bad compact row-order certificate header");
    mpz_class d;
    require(bool(cert >> std::hex >> d) && d > 0,"bad positive denominator");
    require(bool(tape >> magic >> mm >> nn) && magic == "K28INACTOPS1" && mm == m && nn == n,"bad full tape header");
    std::vector<Add> adds;
    std::vector<bool> pivoted(m), seen_column(n);
    int seeds = 0, pivots = 0;
    for (std::string op; tape >> op;) {
        int dst, src;
        long factor;
        if (op == "+") {
            require(bool(tape >> dst >> src >> factor) && 0 <= dst && dst < m && 0 <= src && src < m &&
                    dst != src && chosen[src] && !pivoted[dst] && !pivoted[src] && factor,"invalid decompressor add");
            adds.push_back({dst,src,factor});
        } else if (op == "p") {
            require(bool(tape >> dst >> src) && 0 <= dst && dst < m && 0 <= src && src < n && chosen[dst] &&
                    !pivoted[dst] && !seen_column[src],"invalid decompressor pivot tag");
            pivoted[dst] = true; seen_column[src] = true; ++pivots;
        } else if (op == "s") {
            require(bool(tape >> src) && 0 <= src && src < n && !seen_column[src],"invalid decompressor seed tag");
            seen_column[src] = true; ++seeds;
        } else throw std::runtime_error("unknown decompressor op");
    }
    require(tape.eof() && seeds == f && n == pivots+seeds,"incomplete decompressor");
    std::vector<mpz_class> w(m);
    w[row] = -d;
    for (int r : rows) if (!pivoted[r]) require(bool(cert >> w[r]),"truncated compact relation coefficients");
    require(!(cert >> extra) && cert.eof(),"trailing compact relation coefficients");
    // The hints only decompress a relation. The following distribution and
    // integer equality checks are sufficient even if the hints are malicious.
    for (auto it = adds.rbegin(); it != adds.rend(); ++it) {
        const auto [dst,src,factor] = *it;
        if (w[dst] == 0) continue;
        if (factor > 0) mpz_submul_ui(w[src].get_mpz_t(),w[dst].get_mpz_t(),static_cast<unsigned long>(factor));
        else mpz_addmul_ui(w[src].get_mpz_t(),w[dst].get_mpz_t(),0UL-static_cast<unsigned long>(factor));
    }
    require(w[row] == -d,"extra row coefficient changed");
    for (int i = 0; i < m; ++i) if (i != row && !chosen[i]) require(w[i] == 0,"relation uses a second unselected row");
    mpz_class g = d;
    for (int i : rows) {
        mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),w[i].get_mpz_t());
        if (g == 1) break;
    }
    require(g == 1,"relation is not primitive");
    std::vector<std::vector<Edge>> columns(n);
    for (int i = 0, width; i < m; ++i) {
        require(bool(a >> width) && 0 <= width && width <= n,"bad signed A row width");
        for (int j = 0, col, prev = -1; j < width; ++j) {
            long entry;
            require(bool(a >> col >> entry) && prev < col && col < n && entry,"bad signed A entry");
            prev = col;
            if (w[i] != 0) columns[col].push_back({i,entry});
        }
    }
    require(!(a >> extra) && a.eof(),"trailing signed A data");
    mpz_class v;
    for (int c = 0; c < n; ++c) {
        v = 0;
        for (auto [r,x] : columns[c]) {
            if (x > 0) mpz_addmul_ui(v.get_mpz_t(),w[r].get_mpz_t(),static_cast<unsigned long>(x));
            else mpz_submul_ui(v.get_mpz_t(),w[r].get_mpz_t(),0UL-static_cast<unsigned long>(x));
        }
        require(v == 0,"primitive relation fails at an original column");
    }
    // The selected B must be independently proved nonsingular to identify d
    // as the order. The primitive relation itself has now been verified.
    std::cout << "EXACT_ORIGINAL_ROW_ORDER row=" << row << " denominator_bits=" << mpz_sizeinbase(d.get_mpz_t(),2)
              << " original_columns=" << n << " residual_coefficients=" << f << "\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
}
