#pragma once

// Internal representation of a tape emitted by exact SparseUnitReduce replay.
// This grammar validates the layout, not the mathematical correctness of the
// pivots. Regenerate the tape on the same input before consuming it.
#include <algorithm>
#include <cstdint>
#include <istream>
#include <stdexcept>
#include <string>
#include <vector>

namespace k28 {
inline void need(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

struct Add { int target, source; std::int64_t factor; };
struct Tape {
    std::vector<Add> adds;
    std::vector<bool> pivot_rows;
    std::vector<int> seeds;

    Tape(std::istream& ops, int m, int n) : pivot_rows(m) {
        std::string magic;
        int mm = -1, nn = -1;
        need(bool(ops >> magic >> mm >> nn) && magic == "K28INACTOPS1" && mm == m && nn == n,
             "bad operation tape header");
        std::vector<bool> used(n);
        std::vector<int> touched(m, -1);
        int source = -1, actions = 0;
        for (std::string tag; ops >> tag;) {
            if (tag == "+") {
                int r, p;
                std::int64_t f;
                need(bool(ops >> r >> p >> f) && 0 <= r && r < m && 0 <= p && p < m && r != p &&
                     !pivot_rows[r] && !pivot_rows[p] && f != 0 && (source < 0 || source == p) &&
                     touched[r] != actions, "invalid row addition");
                source = p;
                touched[r] = actions;
                adds.push_back({r, p, f});
            } else if (tag == "p") {
                int r, c;
                need(bool(ops >> r >> c) && 0 <= r && r < m && 0 <= c && c < n &&
                     !pivot_rows[r] && !used[c] && (source < 0 || source == r), "invalid pivot tag");
                source = -1;
                pivot_rows[r] = used[c] = true;
                ++actions;
            } else if (tag == "s") {
                int c;
                need(bool(ops >> c) && 0 <= c && c < n && !used[c] && source < 0, "invalid seed tag");
                used[c] = true;
                seeds.push_back(c);
                ++actions;
            } else {
                throw std::runtime_error("unknown operation tape tag");
            }
        }
        need(ops.eof() && source < 0 && actions == n, "incomplete operation tape");
        std::sort(seeds.begin(), seeds.end());
    }
};
}  // namespace k28
