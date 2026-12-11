// Private exact replay and determinant labels/sign for this SparseUnitReduce engine.
// B must be square. The included repository engine is renamed, not edited.
#define main k28_unused_sparse_unit_main
#include "../SparseUnitReduce.cpp"
#undef main
#include <numeric>

struct DeletedPrefix {
    int n;
    std::vector<int> bits;
    std::vector<unsigned char> deleted;
    explicit DeletedPrefix(int n_) : n(n_), bits(n_ + 1, 0), deleted(n_, 0) {}
    int before(int i) const {
        int s = 0;
        for (++i; i; i -= i & -i) s += bits[i];
        return s;
    }
    void mark(int i) {
        require(0 <= i && i < n && !deleted[i], "repeated deletion in audit");
        deleted[i] = 1;
        for (++i; i <= n; i += i & -i) ++bits[i];
    }
};

int main(int argc, char **argv) try {
    require(argc == 6, "usage: unit-bridge selected.sparse pivots core.sparse public-core.map core.index.map");
    Matrix mat = Matrix::read(argv[1], unlimited);
    require(mat.m == mat.n, "selected input must be square");
    const int n = mat.n;
    std::ifstream tr(argv[2]);
    require(bool(tr), "cannot open pivot trace");
    Line line;
    require(bool(std::getline(tr, line.text))
            && line.text == "K28UNIT1 " + std::to_string(n) + " " + std::to_string(n),
            "pivot trace header is not canonical K28UNIT1");
    DeletedPrefix dr(n), dc(n);
    bool pivot_sign = false, cofactor_sign = false;
    std::uint64_t count = 0;
    while (std::getline(tr, line.text)) {
        line.pos = 0;
        int r = line.number<int>(), c = line.number<int>();
        line.end();
        require(0 <= r && r < n && 0 <= c && c < n, "out-of-range pivot coordinates");
        require(!dr.deleted[r] && !dc.deleted[c] && !mat.pivoted_row[r] && !mat.pivoted_col[c],
                "pivot row/column was previously deleted");
        // This engine never transposes/moves rows: mat.pivot below empties r.
        // Thus r is the original selected-matrix row label throughout replay.
        int rr = r - dr.before(r);
        int cc = c - dc.before(c);
        Integer x = mat.value(r, c);
        require(unit(x), "nonunit pivot before replay");
        pivot_sign ^= x == -1;
        cofactor_sign ^= (rr + cc) & 1;
        mat.pivot(r, c, unlimited);
        dr.mark(r);
        dc.mark(c);
        ++count;
    }
    require(tr.eof(), "interrupted trace read");
    mat.progress("audited_replay_complete");
    require(int(count) == n - mat.nonzero_rows, "unexpected zero nonpivot row in nonsingular selected minor");
    mat.write_core(argv[3], argv[4]);
    const int k = n - int(count);
    require(mat.nonzero_rows == k, "core square residual count mismatch");
    std::vector<int> active_rows, active_columns;
    for (int r = 0; r < n; ++r) if (!mat.rows[r].empty()) {
        require(!dr.deleted[r] && !mat.pivoted_row[r], "deleted row leaked into core");
        active_rows.push_back(r);
        // With no physical row permutations, sorted active ranks are identity.
        require(r - dr.before(r) == int(active_rows.size()) - 1, "unexpected output row permutation");
    }
    for (int c = 0; c < n; ++c) if (!dc.deleted[c]) {
        require(!mat.pivoted_col[c], "deleted column leaked into core");
        active_columns.push_back(c);
    }
    require(int(active_columns.size()) == k, "core dimensions differ from labels");
    bool total_sign = pivot_sign ^ cofactor_sign;
    std::ofstream map(argv[5]);
    require(bool(map), "cannot create labelled core map");
    map << "K28SELECTEDCORE1 " << k << ' ' << k << '\n';
    map << "original_selected_row_ids";
    for (int original : active_rows) map << ' ' << original;
    map << "\noriginal_retained_column_ids";
    for (int c : active_columns) map << ' ' << c;
    map << "\npivots " << count << '\n';
    map << "row_additions " << mat.row_adds << '\n';
    map << "physical_row_permutation identity_after_pivot_row_deletion" << '\n';
    map << "output_column_order ascending_original_column_labels" << '\n';
    map << "pivot_unit_sign " << (pivot_sign ? -1 : 1) << '\n';
    map << "active_label_cofactor_sign " << (cofactor_sign ? -1 : 1) << '\n';
    map << "core_output_row_permutation_sign 1\n";
    map << "selected_to_core_det_sign " << (total_sign ? -1 : 1) << '\n';
    map << "RELATION det_selected = (" << (total_sign ? -1 : 1) << ") * det_core\n";
    map.close();
    require(bool(map), "error writing labelled core map");
    std::cout << "UNIT_DET_SIGN_AUDIT pivots=" << count << " core=" << k
              << " unit_sign=" << (pivot_sign ? -1 : 1)
              << " cofactor_sign=" << (cofactor_sign ? -1 : 1)
              << " output_row_sign=1 selected_to_core_det_sign=" << (total_sign ? -1 : 1) << '\n';
    return 0;
} catch (const std::exception &e) {
    std::cerr << "UNIT_DET_SIGN_ERROR " << e.what() << '\n';
    return 1;
}
