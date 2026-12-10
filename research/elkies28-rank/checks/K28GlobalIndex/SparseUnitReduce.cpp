// Sparse exact integer elimination, using only pivots equal to +1 or -1.
// Build: c++ -O3 -std=c++17 -Wall -Wextra -o sparse-unit SparseUnitReduce.cpp
// Search: sparse-unit input.sparse --trace pivots --core core.sparse
// Replay: sparse-unit input.sparse --replay pivots --core core.sparse
// Inactive-column search (keeps these coordinates in the implicit core):
//   sparse-unit input.sparse --inactivate 1 --max-score 150 --trace pivots
// No operation uses floating point or reduces the coefficients modulo a prime.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr std::uint64_t unlimited = std::numeric_limits<std::uint64_t>::max();

static void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

static Integer narrow(Wide x) {
    if (x < std::numeric_limits<Integer>::min() || x > std::numeric_limits<Integer>::max())
        throw std::runtime_error("exact coefficient out of signed 64-bit range");
    return static_cast<Integer>(x);
}

static std::uint64_t magnitude(Integer x) {
    return x < 0 ? std::uint64_t(-Wide(x)) : std::uint64_t(x);
}

static bool unit(Integer x) { return x == 1 || x == -1; }

struct Line {
    std::string text;
    std::size_t pos = 0;

    void space() {
        while (pos < text.size() && (text[pos] == ' ' || text[pos] == '\t' || text[pos] == '\r'))
            ++pos;
    }

    template<class T> T number() {
        space();
        T n{};
        auto parsed = std::from_chars(text.data() + pos, text.data() + text.size(), n);
        if (parsed.ec != std::errc{}) throw std::runtime_error("invalid sparse-text integer");
        pos = std::size_t(parsed.ptr - text.data());
        if (pos < text.size() && text[pos] != ' ' && text[pos] != '\t' && text[pos] != '\r')
            throw std::runtime_error("invalid sparse-text delimiter");
        return n;
    }

    void end() {
        space();
        require(pos == text.size(), "trailing data on sparse-text line");
    }
};

struct Buckets {
    std::vector<int> pos;
    std::vector<std::vector<int>> list;
    std::set<int> nonempty;
    explicit Buckets(int n) : pos(n, -1), list(1) {}

    void put(int id, int degree) {
        if (degree == 0) return;
        if (int(list.size()) <= degree) list.resize(degree + 1);
        auto& bucket = list[degree];
        if (bucket.empty()) nonempty.insert(degree);
        pos[id] = int(bucket.size());
        bucket.push_back(id);
    }

    void remove(int id, int degree) {
        if (degree == 0) return;
        auto& bucket = list[degree];
        const int tail = bucket.back();
        bucket[pos[id]] = tail;
        pos[tail] = pos[id];
        bucket.pop_back();
        pos[id] = -1;
        if (bucket.empty()) nonempty.erase(degree);
    }

    void change(int id, int from, int to) {
        if (from == to) return;
        remove(id, from);
        put(id, to);
    }
};

struct Entry { Integer x; int col; int index_in_col; };
struct Incidence { int row; int index_in_row; };
struct Candidate {
    std::uint64_t score = unlimited;
    int row = -1, col = -1, width = 0, degree = 0;
};

struct Matrix {
    int m, n;
    std::vector<std::vector<Entry>> rows;
    std::vector<std::vector<Incidence>> cols;
    std::vector<Entry> scratch;
    std::vector<bool> pivoted_row, pivoted_col;
    Buckets row_degrees, col_degrees;
    std::uint64_t nnz = 0, peak_nnz = 0, max_value = 0, row_adds = 0, merge_work = 0;
    int pivots = 0, inactive = 0, nonzero_rows = 0, nonzero_cols = 0;
    std::ostream* ops = nullptr;

    Matrix(int row_count, int col_count)
        : m(row_count), n(col_count), rows(m), cols(n), pivoted_row(m), pivoted_col(n),
          row_degrees(m), col_degrees(n) {}

    static Matrix read(const std::string& path, std::uint64_t max_nnz) {
        std::ifstream input(path);
        Line line;
        require(bool(std::getline(input, line.text)), "cannot read sparse matrix header: " + path);
        const int m = line.number<int>(), n = line.number<int>();
        line.end();
        require(m >= 0 && n >= 0 && m < std::numeric_limits<int>::max() &&
                n < std::numeric_limits<int>::max(), "invalid dimensions");
        Matrix mat(m, n);
        for (int r = 0; r < m; ++r) {
            require(bool(std::getline(input, line.text)), "missing sparse matrix row");
            line.pos = 0;
            const int k = line.number<int>();
            require(k >= 0 && k <= n, "invalid sparse matrix row length");
            require(std::uint64_t(k) <= max_nnz - mat.nnz, "input exceeds max-nnz budget");
            auto& row = mat.rows[r];
            row.reserve(k);
            int previous = -1;
            for (int j = 0; j < k; ++j) {
                const int col = line.number<int>();
                const Integer x = line.number<Integer>();
                require(col > previous && col < n && x != 0, "unsorted or invalid sparse entry");
                previous = col;
                auto& incidence = mat.cols[col];
                row.push_back(Entry{x, col, int(incidence.size())});
                incidence.push_back(Incidence{r, j});
                mat.max_value = std::max(mat.max_value, magnitude(x));
            }
            line.end();
            mat.nnz += k;
            mat.row_degrees.put(r, k);
            mat.nonzero_rows += k != 0;
        }
        require(!std::getline(input, line.text) && input.eof(), "trailing data or matrix input error");
        for (int col = 0; col < n; ++col) {
            const int k = int(mat.cols[col].size());
            mat.col_degrees.put(col, k);
            mat.nonzero_cols += k != 0;
        }
        mat.peak_nnz = mat.nnz;
        return mat;
    }

    static std::uint64_t markowitz(int width, int degree) {
        return std::uint64_t(width - 1) * std::uint64_t(degree - 1);
    }

    Candidate choose(int sample) const {
        Candidate best;
        auto consider = [&](int r, int c, int w, int d) {
            const auto score = markowitz(w, d);
            if (std::tie(score, w, d, r, c) <
                std::tie(best.score, best.width, best.degree, best.row, best.col))
                best = Candidate{score, r, c, w, d};
        };
        // Sample rows and columns independently by increasing degree. Scores
        // are always live; heuristics affect only discovery, not replay.
        int sampled = 0;
        for (int w : row_degrees.nonempty) {
            for (int r : row_degrees.list[w]) {
                bool eligible = false;
                for (const Entry& e : rows[r]) if (unit(e.x)) {
                    eligible = true;
                    const int d = int(cols[e.col].size());
                    consider(r, e.col, w, d);
                }
                if (best.score == 0 && best.width == w) return best;
                if (eligible && ++sampled >= sample) break;
            }
            if (sampled >= sample) break;
        }
        sampled = 0;
        for (int d : col_degrees.nonempty) {
            for (int c : col_degrees.list[d]) {
                bool eligible = false;
                for (const auto& p : cols[c]) if (unit(rows[p.row][p.index_in_row].x)) {
                    eligible = true;
                    const int w = int(rows[p.row].size());
                    consider(p.row, c, w, d);
                }
                if (best.score == 0 && (best.width == 1 || d == 1)) return best;
                if (eligible && ++sampled >= sample) break;
            }
            if (sampled >= sample) break;
        }
        return best;
    }

    Integer value(int r, int c) const {
        const auto& row = rows[r];
        auto it = std::lower_bound(row.begin(), row.end(), c,
                                   [](const Entry& e, int col) { return e.col < col; });
        return it != row.end() && it->col == c ? it->x : 0;
    }

    void add_entry(int r, int c, Integer x) {
        auto& incidence = cols[c];
        const int size = int(incidence.size());
        incidence.push_back(Incidence{r, int(scratch.size())});
        col_degrees.change(c, size, size + 1);
        nonzero_cols += size == 0;
        scratch.push_back(Entry{x, c, size});
        ++nnz;
        max_value = std::max(max_value, magnitude(x));
    }

    void remove_entry(const Entry& e) {
        auto& incidence = cols[e.col];
        const int size = int(incidence.size());
        const auto tail = incidence.back();
        incidence[e.index_in_col] = tail;
        rows[tail.row][tail.index_in_row].index_in_col = e.index_in_col;
        incidence.pop_back();
        col_degrees.change(e.col, size, size - 1);
        nonzero_cols -= size == 1;
        --nnz;
    }

    void retain_entry(Entry e, Integer x) {
        cols[e.col][e.index_in_col].index_in_row = int(scratch.size());
        e.x = x;
        scratch.push_back(e);
        max_value = std::max(max_value, magnitude(x));
    }

    // Ri <- Ri - factor Rp. Positive or negative factor is exact, with
    // checked range for all new coefficients; no silently wrapped integer.
    void reduce_row(int i, int p, Wide factor) {
        auto& old = rows[i];
        const auto& pivot = rows[p];
        const int old_size = int(old.size());
        scratch.clear();
        std::size_t a = 0, b = 0;
        while (a < old.size() || b < pivot.size()) {
            if (b == pivot.size() || (a < old.size() && old[a].col < pivot[b].col)) {
                retain_entry(old[a], old[a].x);
                ++a;
            } else if (a == old.size() || pivot[b].col < old[a].col) {
                add_entry(i, pivot[b].col, narrow(-factor * pivot[b].x));
                ++b;
            } else {
                const Integer x = narrow(Wide(old[a].x) - factor * pivot[b].x);
                if (x) retain_entry(old[a], x);
                else remove_entry(old[a]);
                ++a;
                ++b;
            }
        }
        ++row_adds;
        merge_work += old.size() + pivot.size();
        const int new_size = int(scratch.size());
        nonzero_rows -= new_size == 0;
        row_degrees.change(i, old_size, new_size);
        if (!new_size) std::vector<Entry>().swap(old);
        else {
            old.swap(scratch);
            if (old.capacity() > 4 * old.size() && old.capacity() > 256) old.shrink_to_fit();
        }
        peak_nnz = std::max(peak_nnz, nnz);
        if (ops) *ops << "+ " << i << ' ' << p << ' ' << narrow(factor) << '\n';
    }

    // After eliminating all other entries in column c, column additions can
    // clear the non-pivot entries of row r without changing the submatrix.
    // Deleting the resulting unit block preserves the presented abelian group.
    void pivot(int r, int c, std::uint64_t max_nnz) {
        require(0 <= r && r < m && 0 <= c && c < n && !pivoted_row[r] && !pivoted_col[c],
                "invalid or repeated pivot coordinate");
        const Integer x = value(r, c);
        require(unit(x), "nonunit pivot at (" + std::to_string(r) + "," + std::to_string(c) + ")");
        auto& incident = cols[c];
        const auto score = markowitz(int(rows[r].size()), int(incident.size()));
        require(score <= max_nnz - nnz, "pivot would exceed max-nnz budget");
        while (incident.size() > 1) {
            auto target = incident.back();
            if (target.row == r) target = incident[incident.size() - 2];
            const Wide factor = Wide(x) * rows[target.row][target.index_in_row].x;
            reduce_row(target.row, r, factor);
        }
        for (const auto& e : rows[r]) remove_entry(e);
        row_degrees.remove(r, int(rows[r].size()));
        std::vector<Entry>().swap(rows[r]);
        std::vector<Incidence>().swap(incident);
        --nonzero_rows;
        pivoted_row[r] = true;
        pivoted_col[c] = true;
        ++pivots;
        if (ops) *ops << "p " << r << ' ' << c << '\n';
    }

    // Drop a coordinate from the *search projection*, not from the group.
    // Any later unit pivot is valid on the unprojected matrix: row additions
    // commute with forgetting these columns. Empty projected rows are still
    // residual relations. No implicit (unprojected) core is written here.
    void hide(int c) {
        require(0 <= c && c < n && !pivoted_col[c], "invalid or repeated inactive column");
        auto& incident = cols[c];
        while (!incident.empty()) {
            const auto target = incident.back();
            auto& row = rows[target.row];
            const int width = int(row.size());
            const auto e = row[target.index_in_row];
            remove_entry(e);
            row.erase(row.begin() + target.index_in_row);
            for (int j = target.index_in_row; j < int(row.size()); ++j)
                cols[row[j].col][row[j].index_in_col].index_in_row = j;
            row_degrees.change(target.row, width, width - 1);
            if (row.empty()) {
                --nonzero_rows;
                std::vector<Entry>().swap(row);
            }
        }
        std::vector<Incidence>().swap(incident);
        pivoted_col[c] = true;
        ++inactive;
        if (ops) *ops << "s " << c << '\n';
    }

    int next_inactive() const {
        if (!col_degrees.nonempty.empty())
            return col_degrees.list[*col_degrees.nonempty.rbegin()].back();
        const auto it = std::find(pivoted_col.begin(), pivoted_col.end(), false);
        return it == pivoted_col.end() ? -1 : int(it - pivoted_col.begin());
    }

    void progress(const char* phase, std::uint64_t next_score = unlimited) const {
        std::cerr << phase << " pivots=" << pivots << " core_rows=" << m - pivots
                  << " nonzero_rows=" << nonzero_rows << " core_cols=" << n - pivots
                  << " nonzero_cols=" << nonzero_cols << " nnz=" << nnz << " peak_nnz=" << peak_nnz
                  << " max_abs=" << max_value << " row_adds=" << row_adds << " merge_work=" << merge_work;
        if (inactive)
            std::cerr << " inactive_cols=" << inactive << " unknown_cols=" << n - pivots - inactive;
        if (next_score != unlimited) std::cerr << " next_score=" << next_score;
        std::cerr << '\n';
    }

    // Drop zero rows only, not zero columns. Keep ascending original order.
    void write_core(const std::string& path, const std::string& map_path) const {
        std::ofstream out(path);
        require(bool(out), "cannot open core output: " + path);
        out << nonzero_rows << ' ' << n - pivots << '\n';
        std::vector<int> new_column(n, -1);
        int count = 0;
        for (int c = 0; c < n; ++c) if (!pivoted_col[c]) new_column[c] = count++;
        for (const auto& row : rows) if (!row.empty()) {
            out << row.size();
            for (const auto& e : row) out << ' ' << new_column[e.col] << ' ' << e.x;
            out << '\n';
        }
        out.close();
        require(bool(out), "error writing core: " + path);
        if (!map_path.empty()) {
            std::ofstream ids(map_path);
            require(bool(ids), "cannot open core map output: " + map_path);
            ids << nonzero_rows << ' ' << n - pivots << '\n';
            for (int r = 0; r < m; ++r) if (!rows[r].empty()) ids << r << '\n';
            for (int c = 0; c < n; ++c) if (!pivoted_col[c]) ids << c << '\n';
            ids.close();
            require(bool(ids), "error writing core map: " + map_path);
        }
    }
};

int main(int argc, char** argv) {
    try {
        require(argc >= 2, "usage: sparse-unit input.sparse [--trace file | --replay file] "
                "[--core file [--map file]] [--max-nnz N] [--max-score N] [--max-pivots N] [--sample N] "
                "[--inactivate 0|1] [--ops file]");
        std::string trace_path, replay_path, core_path, map_path, ops_path;
        std::uint64_t max_nnz = 12'000'000, max_score = unlimited, max_pivots = unlimited, sample = 16;
        bool inactivate = false;
        for (int i = 2; i < argc; i += 2) {
            require(i + 1 < argc, "option requires an argument");
            const std::string option = argv[i], arg = argv[i + 1];
            if (option == "--trace") trace_path = arg;
            else if (option == "--replay") replay_path = arg;
            else if (option == "--core") core_path = arg;
            else if (option == "--map") map_path = arg;
            else if (option == "--ops") ops_path = arg;
            else {
                Line line{arg};
                const auto val = line.number<std::uint64_t>();
                line.end();
                if (option == "--max-nnz") max_nnz = val;
                else if (option == "--max-score") max_score = val;
                else if (option == "--max-pivots") max_pivots = val;
                else if (option == "--sample") sample = val;
                else if (option == "--inactivate") {
                    require(val <= 1, "--inactivate must be 0 or 1");
                    inactivate = val == 1;
                } else throw std::runtime_error("unknown option: " + option);
            }
        }
        require(trace_path.empty() || replay_path.empty(), "--trace and --replay are exclusive");
        require(map_path.empty() || !core_path.empty(), "--map requires --core");
        require(!inactivate || core_path.empty(), "inactive columns require an implicit core");
        require(sample > 0 && sample < std::uint64_t(std::numeric_limits<int>::max()), "invalid sample");
        const std::string trace_magic = inactivate ? "K28INACT1" : "K28UNIT1";
        auto mat = Matrix::read(argv[1], max_nnz);
        std::ofstream ops;
        if (!ops_path.empty()) {
            require(inactivate && !replay_path.empty(), "--ops requires --inactivate 1 --replay");
            ops.open(ops_path);
            require(bool(ops), "cannot write operation tape: " + ops_path);
            ops << "K28INACTOPS1 " << mat.m << ' ' << mat.n << '\n';
            mat.ops = &ops;
        }
        mat.progress("begin");
        if (!replay_path.empty()) {
            std::ifstream in(replay_path);
            std::string header;
            require(bool(std::getline(in, header)), "cannot read trace: " + replay_path);
            std::istringstream fields(header);
            std::string magic, extra;
            int m = -1, n = -1;
            require(bool(fields >> magic >> m >> n) && !(fields >> extra) &&
                    magic == trace_magic && m == mat.m && n == mat.n, "trace header does not match input");
            Line line;
            while (std::getline(in, line.text)) {
                line.pos = 0;
                const int r = line.number<int>(), c = line.number<int>();
                line.end();
                if (inactivate && r == -1) mat.hide(c);
                else mat.pivot(r, c, max_nnz);
                if ((mat.pivots + mat.inactive) % 10000 == 0) mat.progress("replay");
            }
            require(in.eof(), "trace input error");
            mat.progress(inactivate ? "replayed_implicit_core" : "replayed_units_only");
        } else {
            std::ofstream trace;
            if (!trace_path.empty()) {
                trace.open(trace_path);
                require(bool(trace), "cannot write trace: " + trace_path);
                trace << trace_magic << ' ' << mat.m << ' ' << mat.n << '\n';
            }
            const char* reason = "pivot_limit";
            std::uint64_t next_score = unlimited;
            while (std::uint64_t(mat.pivots) < max_pivots) {
                if (mat.pivots + mat.inactive == mat.n) { reason = "complete"; break; }
                const Candidate p = mat.choose(int(sample));
                next_score = p.score;
                if (p.row >= 0 && p.score <= max_score && p.score <= max_nnz - mat.nnz) {
                    mat.pivot(p.row, p.col, max_nnz);
                    if (trace.is_open()) trace << p.row << ' ' << p.col << '\n';
                } else if (inactivate) {
                    const int c = mat.next_inactive();
                    mat.hide(c);
                    if (trace.is_open()) trace << "-1 " << c << '\n';
                } else {
                    reason = p.row < 0 ? "no_unit_found" : p.score > max_score ? "score_limit" : "fill_budget";
                    break;
                }
                if ((mat.pivots + mat.inactive) % 5000 == 0) mat.progress("search", p.score);
            }
            if (trace.is_open()) {
                trace.close();
                require(bool(trace), "error writing trace");
            }
            mat.progress(reason, next_score);
        }
        if (ops.is_open()) {
            ops.close();
            require(bool(ops), "error writing operation tape");
        }
        if (!core_path.empty()) mat.write_core(core_path, map_path);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << '\n';
        return 1;
    }
}
