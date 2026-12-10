// Exact all-integer verification of a selected-row primitive relation.
// This verifier has no modular determinant, CRT, or floating-point arithmetic.
#include "GmpMinimal.hpp"
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
static inline void require(bool ok, const char *what) { if (!ok) throw std::runtime_error(what); }
struct Add { int dst, src; long factor; };
struct Edge { int row; long value; };
int main(int argc, char **argv) try {
    require(argc == 5, "usage: native-row-verify SIGNED_A SORTED_B_ROWS GLOBAL_ROW_OP_HINTS CERTIFICATE");
    std::ifstream a(argv[1]), selected(argv[2]), tape(argv[3]), cert(argv[4]);
    int m, n, mm, nn, k, row, f;
    std::string magic, extra;
    require(bool(a >> m >> n) && 0 < n && n < m && m <= 200000, "bad signed A dimensions");
    require(bool(selected >> magic >> mm >> nn >> k) && magic == "K28ROWS1" && mm == m && nn == n && k == n,
            "bad minor row-list header");
    std::vector<int> rows(n);
    std::vector<bool> chosen(m);
    for (int i = 0, prev = -1; i < n; ++i) {
        require(bool(selected >> rows[i]) && prev < rows[i] && rows[i] < m, "bad selected row ID");
        chosen[prev = rows[i]] = true;
    }
    selected >> std::ws;
    require(selected.peek() == std::char_traits<char>::eof() && selected.eof(), "trailing selected IDs");
    require(bool(cert >> magic >> mm >> nn >> row >> f) && magic == "K28ROWORDER2" && mm == m && nn == n &&
            0 <= row && row < m && !chosen[row] && 0 <= f && f <= n, "bad compact row-order certificate header");
    cert >> std::dec; tape >> std::dec;
    cert >> std::hex;
    NativeBigInt d;
    std::string den;
    require(bool(cert >> den) && !den.empty(), "bad positive denominator");
    require(den.find_first_not_of("0123456789abcdef") == std::string::npos, "nonhex denominator");
    d.setHex(den);
    require(d.sign() > 0, "bad positive denominator");
    cert >> std::dec;
    require(bool(tape >> magic >> mm >> nn) && magic == "K28INACTOPS1" && mm == m && nn == n,
            "bad full tape header: expected K28INACTOPS1 m n, with n=92638");
    std::vector<Add> adds;
    std::vector<bool> pivoted(m), seen_column(n);
    int seeds = 0, pivots = 0;
    for (std::string op; tape >> op;) {
        int dst, src; long factor;
        if (op == "+") {
            require(bool(tape >> dst >> src >> factor) && 0 <= dst && dst < m && 0 <= src && src < m &&
                    dst != src && chosen[src] && !pivoted[dst] && !pivoted[src] && factor, "invalid decompressor add");
            adds.push_back({dst, src, factor});
        } else if (op == "p") {
            require(bool(tape >> dst >> src) && 0 <= dst && dst < m && 0 <= src && src < n && chosen[dst] &&
                    !pivoted[dst] && !seen_column[src], "invalid decompressor pivot tag");
            pivoted[dst] = true; seen_column[src] = true; ++pivots;
        } else if (op == "s") {
            require(bool(tape >> src) && 0 <= src && src < n && !seen_column[src], "invalid decompressor seed tag");
            seen_column[src] = true; ++seeds;
        } else throw std::runtime_error("unknown decompressor op");
    }
    require(tape.eof() && seeds == f && n == pivots + seeds, "incomplete decompressor");
    std::vector<NativeBigInt> w(m);
    w[row] = d; w[row].negate();
    std::vector<int> coefficientRows;
    for (int r : rows) if (!pivoted[r]) coefficientRows.push_back(r);
    require(int(coefficientRows.size()) == f, "wrong nonpivot coefficient count");
    std::string hexCoefficient;
    for (int r : coefficientRows) {
        require(bool(cert >> hexCoefficient), "truncated compact relation coefficients");
        w[r].setHex(hexCoefficient);
    }
    cert >> std::ws;
    require(cert.peek() == std::char_traits<char>::eof() && cert.eof(), "trailing compact relation coefficients");
    for (auto it = adds.rbegin(); it != adds.rend(); ++it) {
        const auto [dst, src, factor] = *it;
        if (w[dst].sign() == 0) continue;
        if (factor > 0) w[src].submul_ui(w[dst], static_cast<unsigned long>(factor));
        else w[src].addmul_ui(w[dst], 0UL - static_cast<unsigned long>(factor));
    }
    require(w[row] != d && w[row].sign() < 0, "extra row coefficient changed");
    NativeBigInt negd = d; negd.negate();
    require(w[row] == negd, "extra row coefficient changed");
    for (int i = 0; i < m; ++i) if (i != row && !chosen[i]) require(w[i].sign() == 0, "relation uses a second unselected row");
    NativeBigInt g = d;
    for (int i : rows) {
        w[i].gcdTo(g);
        if (g == NativeBigInt(1)) break;
    }
    require(g == NativeBigInt(1), "relation is not primitive");
    std::vector<std::vector<Edge>> columns(n);
    for (int i = 0, width; i < m; ++i) {
        require(bool(a >> width) && 0 <= width && width <= n, "bad signed A row width");
        for (int j = 0, col, prev = -1; j < width; ++j) {
            long entry;
            require(bool(a >> col >> entry) && prev < col && col < n && entry, "bad signed A entry");
            prev = col;
            if (w[i].sign() != 0) columns[col].push_back({i, entry});
        }
    }
    a >> std::ws;
    require(a.peek() == std::char_traits<char>::eof() && a.eof(), "trailing signed A data");
    NativeBigInt v;
    for (int c = 0; c < n; ++c) {
        v = NativeBigInt(0);
        for (auto [r, x] : columns[c]) {
            if (x > 0) v.addmul_ui(w[r], static_cast<unsigned long>(x));
            else v.submul_ui(w[r], 0UL - static_cast<unsigned long>(x));
        }
        require(v.sign() == 0, "primitive relation fails at an original column");
    }
    std::cout << "EXACT_ORIGINAL_ROW_ORDER row=" << row << " denominator_bits=" << d.bitLengthEstimate()
              << " original_columns=" << n << " residual_coefficients=" << f << '\n';
    return 0;
} catch (const std::exception &e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
}
