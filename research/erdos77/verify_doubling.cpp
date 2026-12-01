// Upper enclosures for the mixed-clique and dependent-random-choice recurrences.
// Build and run: c++ -O2 -std=c++17 verify_doubling.cpp -o /tmp/check-doubling
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
using Wide = __int128_t;
#ifndef ERDOS77_CHECKPOINT_GRID
constexpr int D = 96, N = 2 * D;
#else
constexpr int D = 160, N = 300;
#endif
constexpr int bins = 96;
constexpr Int scale = 100000000, log_scale = 1000000000000;
constexpr Int infinity = 100 * scale;
using Table = std::array<std::array<Int, N+1>, N+1>;
using Costs = std::array<std::array<std::vector<Int>, bins>, N+1>;

Int ceil_ratio(Wide a, Int b) {
    if (a < 0 || b <= 0) throw std::logic_error("invalid upper quotient");
    return static_cast<Int>((a+b-1)/b);
}

struct Interval { Int lo, hi; };

// 2 atanh(num/den) for 0 <= num/den <= 1/3, at log_scale.
Interval log_series(Int num, Int den) {
    Int z_lo = Wide(num)*log_scale/den, z_hi = ceil_ratio(Wide(num)*log_scale, den);
    Int z2_lo = Wide(z_lo)*z_lo/log_scale, z2_hi = ceil_ratio(Wide(z_hi)*z_hi, log_scale);
    Int l = z_lo, u = z_hi, lower = 0, upper = 0;
    for (int j=1; j<=31; j+=2) {
        lower += 2*l/j;
        upper += ceil_ratio(2*u, j);
        l = Wide(l)*z2_lo/log_scale;
        u = ceil_ratio(Wide(u)*z2_hi, log_scale);
    }
    // The omitted tail is at most 2 z^33 / [33(1-z^2)] < z^33.
    return {lower, upper+u};
}

std::vector<Interval> log_table(int limit) {
    std::vector<Interval> logs(limit+1);
    auto two = log_series(1,3);
    int power = 1, exponent = 0;
    for (int k=1; k<=limit; ++k) {
        if (2*power == k) { power*=2; ++exponent; }
        auto rest = log_series(k-power,k+power);
        logs[k] = {exponent*two.lo+rest.lo,exponent*two.hi+rest.hi};
    }
    return logs;
}

// H(a,b) = (a+b)ln(a+b)-a ln(a)-b ln(b), with the convention 0 ln(0)=0.
Interval entropy(const std::vector<Interval>& logs, int a, int b) {
    auto total = logs[a+b], x = logs[a], y = logs[b];
    return {(a+b)*total.lo-a*x.hi-b*y.hi,(a+b)*total.hi-a*x.lo-b*y.lo};
}

Int sqrt_up(Int v) {
    if (v < 0) throw std::logic_error("negative radicand");
    Int s = static_cast<Int>(std::sqrt(static_cast<double>(v)));
    while (s*s < v) ++s;
    while (s>0 && (s-1)*(s-1) >= v) --s;
    return s;
}

Int sweep(int x, int y, bool swap_axes, Int initial, const Table& f,
          const Table& prefix, const Costs& costs, const std::array<Int,bins+1>& loss) {
    auto at = [&](int k) { return swap_axes ? f[y][k] : f[k][y]; };
    auto sum = [&](int k) { return swap_axes ? prefix[y][k] : prefix[k][y]; };
    Int prior = swap_axes ? f[y-1][x] : f[x][y-1];
    if (x<2 || prior==0) return initial;
    Int best = initial;
    for (int b=1; b<bins; ++b) {
        Int terminal = infinity;
        for (int h=1; h<x; ++h) {
            Int a = at(h), c = at(x-h);
            Int integral = ceil_ratio(sum(x-1)-sum(x-h)+initial, D);
            // Here f <= 4 ln(2) and integral <= 2 * 4 ln(2) in unscaled units.
            Wide radicand = Wide(a-c)*(a-c)+4*Wide(integral)*loss[b];
            if (radicand > INT64_MAX/2) throw std::overflow_error("square root");
            Int root = sqrt_up(static_cast<Int>(radicand));
            terminal = std::min(terminal,ceil_ratio(a+c+root,2));
        }
        const auto& pivot_cost = costs[x][b];
        for (int h=1; h<static_cast<int>(pivot_cost.size()); ++h)
            terminal = std::min(terminal,at(x-h)+pivot_cost[h]);
        best = std::min(best,std::max(prior, terminal)+ceil_ratio(loss[bins-b],D));
    }
    return best;
}

void fill_costs(const std::vector<Interval>& logs, Costs& costs, std::array<Int,bins+1>& loss) {
    for (int b=1; b<=bins; ++b)
        loss[b]=ceil_ratio(Wide(logs[bins].hi-logs[b].lo)*scale,log_scale);
    for (int i=1; i<=N; ++i) for (int b=0; b<bins; ++b) {
        auto& row = costs[i][b];
        row.push_back(0);
        for (int h=1; h*bins < i*b; ++h) {
            auto all = entropy(logs,h*bins,(i-h)*bins);
            auto seen = entropy(logs,h*bins,i*b-h*bins);
            row.push_back(ceil_ratio(Wide(all.hi-seen.lo)*scale, Int(bins)*D*log_scale));
        }
    }
}

Table bounds(Int seed, const std::vector<Interval>& logs, const Costs& costs,
             const std::array<Int,bins+1>& loss) {
    Table f{}, red_sum{}, blue_sum{};
    for (int i=1; i<=N; ++i) {
        std::array<std::array<Int,N+1>,bins> red{};
        for (int j=1; j<=N; ++j) {
            Int bound = ceil_ratio(Wide(entropy(logs,i,j).hi)*scale,D*log_scale);
            if (i<=D && j<=D) bound=std::min(bound,seed);
            Int worst_bin=0;
            for (int b=0; b<bins; ++b) {
                const auto& cr=costs[i][b];
                const auto& cb=costs[j][bins-1-b];
                Int red_only=infinity;
                for (int h=1; h<static_cast<int>(cr.size()); ++h)
                    red_only=std::min(red_only,f[i-h][j]+cr[h]);
                red[b][j]=red_only;
                Int mixed=red_only;
                for (int t=1; t<static_cast<int>(cb.size()); ++t)
                    mixed=std::min(mixed,red[b][j-t]+cb[t]);
                worst_bin=std::max(worst_bin,mixed);
            }
            bound=std::min(bound,worst_bin);
            bound=sweep(i,j,false,bound,f,red_sum,costs,loss);
            bound=sweep(j,i,true,bound,f,blue_sum,costs,loss);
            f[i][j]=bound;
            red_sum[i][j]=red_sum[i-1][j]+bound;
            blue_sum[i][j]=blue_sum[i][j-1]+bound;
            for (auto& row : red) row[j]=std::min(row[j],bound);
        }
    }
    return f;
}

#ifndef ERDOS77_CHECKPOINT_GRID
void check(const Table& f, Int seed, int upto, int numerator, int denominator,
           bool uniform, const std::vector<Interval>& logs) {
    Int max_rate = uniform ? seed : ceil_ratio(Wide(D)*f[upto][upto],upto);
    if (uniform) for (int i=D+1; i<=upto; ++i)
        max_rate=std::max(max_rate,ceil_ratio(Wide(D)*f[i][i],i-1));
    Int log_lower=logs[numerator].lo-logs[denominator].hi;
    if (Wide(max_rate)*log_scale >= Wide(log_lower)*scale)
        throw std::logic_error("claimed comparison did not pass");
    std::cout << (uniform ? "interval" : "endpoint") << " at " << upto << "/" << D
              << ": log upper " << max_rate << "/" << scale << ", base < "
              << numerator << "/" << denominator << "\n";
}

int main() {
    const auto logs = log_table(2*N*bins);
    static Costs costs;
    std::array<Int,bins+1> loss{};
    fill_costs(logs,costs,loss);
    Int seed = ceil_ratio(Wide(logs[2].hi)*scale,2*log_scale);
    auto f = bounds(seed,logs,costs,loss);
    std::cout << "Seed sqrt(2)\n";
    check(f,seed,5*D/4,209,100,true,logs);
    check(f,seed,3*D/2,2406,1000,true,logs);
    check(f,seed,7*D/4,2619,1000,true,logs);
    check(f,seed,2*D,278,100,true,logs);
    check(f,seed,2*D,2765,1000,false,logs);

    seed = ceil_ratio(Wide(logs[211].hi-logs[100].lo)*scale,log_scale);
    f = bounds(seed,logs,costs,loss);
    std::cout << "Seed 2.11\n";
    check(f,seed,2*D,33,10,false,logs);
}
#endif
