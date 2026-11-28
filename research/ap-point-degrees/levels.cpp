#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>

int actual_degree(int N, int m, int x) {
    int total = 0;
    for (int j = 0; j <= 2*m; ++j) {
        int left = j ? x/j : std::numeric_limits<int>::max();
        int right = j < 2*m ? (N-x)/(2*m-j) : std::numeric_limits<int>::max();
        total += std::min(left, right);
    }
    return total;
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    int m = std::atoi(argv[1]);
    if (m < 1 || m > 6) return 1;
    int L = m, width = m*(m+1);
    for (int b = m+1; b <= 2*m; ++b) L = std::lcm(L, b);
    int len = L+width-1, lower = 0, upper = 0, witnessN = 0, witnessValue = 0;
    std::vector<int> baseline(len), counts(len/m+2*m+2), negative_tail, witness;
    std::vector<std::vector<unsigned char>> residues(m, std::vector<unsigned char>(len));
    for (int j = 0; j < m; ++j)
        for (int x = 0; x < len; ++x) residues[j][x] = x % (m+1+j);
    for (int n = 0; n < L; ++n) {
        for (int x = 0; x < len; ++x) baseline[x] = m + x/m;
        for (int j = 0; j < m; ++j) {
            int rem = n % (m+1+j);
            for (int x = 0; x < len; ++x) baseline[x] -= residues[j][x] > rem;
        }
        negative_tail.clear();
        std::fill(counts.begin(), counts.end(), 0);
        for (int value : baseline) {
            auto it = std::upper_bound(negative_tail.begin(), negative_tail.end(), -value);
            if (it == negative_tail.end()) negative_tail.push_back(-value);
            else {
                if (-*it >= value) return 4;
                *it = -value;
            }
            ++counts.at(value);
        }
        upper = std::max(upper, int(negative_tail.size()));
        auto best = std::max_element(counts.begin(), counts.end());
        if (*best <= lower) continue;
        lower = *best;
        int h = 2*m;
        witnessN = (8*h+4)*L+n;
        witness.clear();
        for (int x = 0; x < len; ++x) {
            if (baseline[x] != best-counts.begin()) continue;
            int position = 4*h*L + x;
            witness.push_back(position);
            witness.push_back(witnessN-position);
        }
        std::sort(witness.begin(), witness.end());
        witnessValue = actual_degree(witnessN, m, witness.front());
        if (std::adjacent_find(witness.begin(), witness.end()) != witness.end()) return 2;
        for (int x : witness) if (actual_degree(witnessN, m, x) != witnessValue) return 3;
    }
    std::cout << "k=" << 2*m+1 << " L=" << L << " lower=" << 2*lower
              << " upper=" << 2*upper << " n=" << witnessN+1 << " degree=" << witnessValue << "\n";
    std::cout << "One-based witness positions:";
    for (int x : witness) std::cout << ' ' << x+1;
    std::cout << '\n';
}
