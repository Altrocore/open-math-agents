// Replay the first-entry Pascal envelope with asymmetric inputs from DOUBLING.
// Build: c++ -O2 -std=c++17 verify_checkpoint_envelope.cpp -o /tmp/check-checkpoint-envelope
#define ERDOS77_CHECKPOINT_GRID
#include "verify_doubling.cpp"
#include "checkpoint_gaps.hpp"

// Subdivide each known boundary interval so its entropy cost and classical
// Ramsey bound are enclosed at opposite ends of a small interval.
constexpr int subdivisions = 32;
constexpr int mesh = D * subdivisions;

Int entropy_up(const std::vector<Interval>& logs, int a, int b) {
    return ceil_ratio(Wide(entropy(logs, a, b).hi) * scale, Int(mesh) * log_scale);
}

Int checkpoint_envelope(const Table& f, const std::vector<Interval>& logs,
                        int target, int side) {
    const int threshold = side * subdivisions;
    Int largest = entropy_up(logs, target - threshold, target);
    for (int j = 1; j <= side; ++j) {
        const Int boundary = std::min(f[side][j], f[j][side]);
        for (int step = 1; step <= subdivisions; ++step) {
            const int upper = (j - 1) * subdivisions + step;
            const Int clipped = std::min(boundary, entropy_up(logs, threshold, upper));
            const Int cost = entropy_up(logs, target - threshold, target - upper + 1);
            largest = std::max(largest, clipped + cost);
        }
    }
    return largest;
}

int main() {
    const auto logs = log_table(std::max(2 * N * bins, 10 * mesh));
    static Costs costs;
    std::array<Int, bins+1> loss{};
    fill_costs(logs, costs, loss);
    const Int seed = ceil_ratio(Wide(logs[2].hi) * scale, 2 * log_scale);
    const auto f = bounds(seed, logs, costs, loss);
    check_checkpoint_gaps(f, seed, logs);
    const std::array<Int, 3> expected{114469457, 120683859, 124344918};
    for (const int multiple : {3, 4, 5}) {
        Int best = infinity;
        int best_side = 0;
        for (int side = D; side <= N; ++side) {
            const Int cap = ceil_ratio(checkpoint_envelope(f, logs, multiple * mesh, side), multiple);
            if (cap < best) {
                best = cap;
                best_side = side;
            }
        }
        if (best > expected[multiple - 3]) {
            throw std::logic_error("claimed checkpoint bound did not pass");
        }
        std::cout << "Through " << multiple << "m: log upper " << best << "/" << scale
                  << ", boundary " << best_side << "/" << D << " m\n";
    }
}
