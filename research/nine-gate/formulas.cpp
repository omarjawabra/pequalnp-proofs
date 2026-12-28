// Build short AND/OR formulas on the fixed 5 by 4 grid.
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>

struct Node {
    int cost = -1, left = 0, right = 0;
    char op = 0;
};
std::array<Node, 1 << 20> tree;
std::array<std::vector<int>, 14> layer;
void add(int z, int k, int a, int b, char op) {
    if (tree[z].cost >= 0) return;
    tree[z] = {k, a, b, op};
    layer[k].push_back(z);
}
int emit(int x, int& next) {
    auto [k, a, b, op] = tree[x];
    if (k == 0) return a;
    int l = emit(a, next);
    int r = emit(b, next);
    std::cout << ' ' << op << ' ' << l << ' ' << r;
    return next++;
}
// Two dense tables use a shared pair of rows. Count its OR once.
void build(int rowPair) {
    std::fill(tree.begin(), tree.end(), Node{});
    for (auto& words : layer) words.clear();
    for (int r=0; r<5; ++r) add(15 << (4*r), 0, r, 0, 'i');
    for (int c=0; c<4; ++c) add(0x11111 << c, 0, c+5, 0, 'i');
    if (rowPair >= 0) add(255 << (4*rowPair), 0, 9, 0, 'i');
    for (int k=1; k <= (rowPair >= 0 ? 12 : 13); ++k) {
        for (int i=0; 2*i<k; ++i)
            for (int a : layer[i]) for (int b : layer[k-1-i]) {
                add(a & b, k, a, b, '&');
                add(a | b, k, a, b, '|');
            }
    }
}
int main(int argc, char**) {
    const bool plainOnly = argc > 1;
    std::vector<int> targets;
    for (int z; std::cin >> z;) {
        if (z<0 || z>=(1<<20)) return 1;
        targets.push_back(z);
    }
    for (int pair : {-1,0,1}) {
        if (plainOnly && pair >= 0) break;
        build(pair);
        for (int z : targets) {
            int shared = plainOnly ? -1 : z == 1039222 ? 0 : z == 898914 ? 1 : -1;
            if (shared != pair) continue;
            if (tree[z].cost < 0) {
                if (!plainOnly) return 2;
                std::cout << z << '\n';
                continue;
            }
            std::cout << z;
            int next = 9;
            if (pair >= 0) {
                std::cout << " | " << pair << " " << pair+1;
                ++next;
            }
            emit(z, next);
            std::cout << '\n';
        }
    }
}
