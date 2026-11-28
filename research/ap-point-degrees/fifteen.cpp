#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <thread>
#include <vector>

#if defined(__ARM_NEON) && defined(__aarch64__) && !defined(SCALAR)
#include <arm_neon.h>
#endif

constexpr int m = 7, L = 360360, width = m*(m+1), length = L+width-1;
using Row = std::vector<uint8_t>;
std::array<std::vector<Row>, m> indicators;

int degree(int N, int x) {
    int total = 0;
    for (int j = 0; j <= 2*m; ++j) {
        int a = j ? x/j : std::numeric_limits<int>::max();
        int b = j == 2*m ? std::numeric_limits<int>::max() : (N-x)/(2*m-j);
        total += std::min(a,b);
    }
    return total;
}

int scalar_upper(const Row& penalty) {
    std::vector<int> tails;
    for (int x = 0; x < length; ++x) {
        int key = penalty[x] - x/m;
        auto it = std::upper_bound(tails.begin(), tails.end(), key);
        if (it == tails.end()) tails.push_back(key);
        else *it = key;
    }
    return int(tails.size());
}

int upper(const Row& penalty) {
#if defined(__ARM_NEON) && defined(__aarch64__) && !defined(SCALAR)
    // NOTE: lane p tracks the longest list ending at value >= floor(x/m)-p.
    const uint8x8_t lanes = {0,1,2,3,4,5,6,7};
    const auto zero = vdup_n_u8(0);
    auto dp = zero, best = zero;
    for (int base = 0; base < length; base += m) {
        dp = vext_u8(zero, dp, 7);
        for (int i = 0; i < m && base+i < length; ++i) {
            auto p = vdup_n_u8(penalty[base+i]);
            auto next = vadd_u8(vtbl1_u8(dp,p), vdup_n_u8(1));
            dp = vmax_u8(dp, vand_u8(next, vcge_u8(lanes,p)));
        }
        best = vmax_u8(best,dp);
    }
    return vmaxv_u8(best);
#else
    return scalar_upper(penalty);
#endif
}

struct Result {
    int lower = 0, upper = 0, N = std::numeric_limits<int>::max(), value = 0;
    std::vector<int> points;
};

void witness(Result& best, int n, const std::vector<int>& residues) {
    for (int t = 0; t <= 8; ++t) {
        int shift = t*L;
        int N = n;
        if (N <= 2*(shift+residues.back()))
            N += (1+(2*(shift+residues.back())-N)/L)*L;
        if (N >= best.N) break;
        int value = degree(N,shift+residues.front());
        if (!std::all_of(residues.begin(), residues.end(),
                         [&](int x){return degree(N,shift+x)==value;})) continue;
        best.N = N;
        best.value = value;
        best.points.clear();
        for (int x : residues) best.points.push_back(shift+x);
        for (auto it=residues.rbegin(); it!=residues.rend(); ++it)
            best.points.push_back(N-shift-*it);
        break;
    }
}

int main(int argc, char** argv) {
    int threads = argc==2 ? std::atoi(argv[1]) : 4;
    if (threads < 1 || threads > 16 || argc > 2) return 1;
    int period = m;
    for (int j = 0; j < m; ++j) {
        int b=m+1+j;
        period=std::lcm(period,b);
        for (int r=0; r<b; ++r) {
            Row row(length);
            for (int x=0; x<length; ++x) row[x]=x%b>r;
            indicators[j].push_back(std::move(row));
        }
    }
    if (period!=L) return 2;
    std::atomic<int> next{0}, completed{0};
    std::mutex lock;
    Result best;
    std::vector<std::thread> workers;
    for (int id=0; id<threads; ++id) workers.emplace_back([&] {
        Row penalties(length), counts(length/m+m+1);
        Result local;
        for (int n; (n=next++) < L;) {
            std::array<const uint8_t*,m> a;
            for (int j=0; j<m; ++j) a[j]=indicators[j][n%(m+1+j)].data();
            for (int x=0; x<length; ++x)
                penalties[x]=a[0][x]+a[1][x]+a[2][x]+a[3][x]+a[4][x]+a[5][x]+a[6][x];
            int u=upper(penalties);
            if (n%8192==0 && u!=scalar_upper(penalties)) std::abort();
            local.upper=std::max(local.upper,u);
            if (u>=local.lower) {
                std::fill(counts.begin(),counts.end(),0);
                for (int x=0; x<length; ++x) ++counts[x/m+m-penalties[x]];
                int lo=*std::max_element(counts.begin(),counts.end());
                if (lo>u) std::abort();
                if (lo>=local.lower) {
                    if (lo>local.lower) local.N=std::numeric_limits<int>::max();
                    local.lower=lo;
                    for (int v=0; v<int(counts.size()); ++v) if (counts[v]==lo) {
                        std::vector<int> positions;
                        int start=std::max(0,(v-m)*m), stop=std::min(length,(v+1)*m);
                        for (int x=start; x<stop; ++x)
                            if (x/m+m-penalties[x]==v) positions.push_back(x);
                        if (int(positions.size())!=lo) std::abort();
                        witness(local,n,positions);
                    }
                }
            }
            ++completed;
        }
        std::lock_guard<std::mutex> guard(lock);
        int u=std::max(local.upper,best.upper);
        if (local.lower>best.lower || (local.lower==best.lower && local.N<best.N)) best=local;
        best.upper=u;
    });
    for (auto& w : workers) w.join();
    if (completed!=L || int(best.points.size())!=2*best.lower ||
        !std::is_sorted(best.points.begin(),best.points.end()) ||
        std::adjacent_find(best.points.begin(),best.points.end())!=best.points.end()) return 3;
    for (int x:best.points) if (x<0 || x>best.N || degree(best.N,x)!=best.value) return 4;
    std::cout << "k=15 residues=" << completed << " positions_per_residue=" << length
              << " lower=" << 2*best.lower << " upper=" << 2*best.upper
              << " N=" << best.N << " degree=" << best.value << "\nzero-based points:";
    for (int x:best.points) std::cout << ' ' << x;
    std::cout << '\n';
}
