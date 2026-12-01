#pragma once

// For x=h/m in [left,right], M_h is bounded by the right grid cell,
// by the future low endpoint and by 24^((right-cell_start)m) times
// the order at the left grid endpoint. All three caps use logs per m.
void check_checkpoint_gaps(const Table& f, Int seed, const std::vector<Interval>& logs) {
    constexpr int parts = 64;
    constexpr int steps = D * parts;
    struct Claim {
        int gap_num, gap_den;
        int base_thousandths;
    };
    constexpr Claim claims[] = {
        {5,4,1525}, {3,2,1636}, {2,1,1847}, {12,5,1998},
        {5,2,2033}, {3,1,2191}, {4,1,2443}, {5,1,2634}
    };
    const Int slope = ceil_ratio(Wide(logs[24].hi) * scale, log_scale);
    for (const Claim& claim : claims) {
        const Int right_cap = ceil_ratio(Wide(seed) * claim.gap_num, claim.gap_den);
        Int worst = seed;
        for (int left = steps; left < N * parts; ++left) {
            if (left * claim.gap_den >= steps * claim.gap_num) break;
            const int cell = left / parts;
            const int offset = left % parts + 1;
            const Int interpolated = f[cell][cell] + ceil_ratio(Wide(slope) * offset, steps);
            const Int cap = std::min({f[cell+1][cell+1], right_cap, interpolated});
            worst = std::max(worst, ceil_ratio(Wide(cap) * steps, left));
        }
        if (N * claim.gap_den < D * claim.gap_num)
            worst = std::max(worst, ceil_ratio(Wide(right_cap) * D, N));
        const Int threshold = logs[claim.base_thousandths].lo - logs[1000].hi;
        if (Wide(worst) * log_scale >= Wide(threshold) * scale)
            throw std::logic_error("claimed two-checkpoint bound did not pass");
        std::cout << "Gap " << claim.gap_num << "/" << claim.gap_den
                  << ": log upper " << worst << "/" << scale
                  << ", base < " << claim.base_thousandths << "/1000\n";
    }
    // These comparisons use the existing fivefold forward bound and
    // the separate CD3 extraction theorem for a thousandfold interval.
    constexpr Int fivefold = 124344918, peak = 124721613;
    constexpr Int near_low = 141421358, denom = 100000000;
    static_assert(near_low * near_low > 2 * denom * denom && near_low < 141421360);
    const Interval low_log = log_series(near_low - denom, near_low + denom);
    if (179 * seed >= 10 * 5 * fivefold || 3598 * seed >= 1000 * peak ||
        Wide(low_log.hi) * scale * 1000000 >= Wide(278) * 1000 * peak * log_scale)
        throw std::logic_error("gap or density conversion failed");
    std::cout << "Fivefold gap 17.9, thousandfold gap 3598, near-low density < 0.000278\n";
}
