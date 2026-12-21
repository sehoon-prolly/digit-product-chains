// A witness search for OEIS A340907. Only the resulting integers enter Lean.
#include <cstdint>
#include <iostream>
#include <set>

using Number = std::uint64_t;

Number product(Number n) {
    Number p = 1;
    while (n != 0) {
        p *= n % 10;
        n /= 10;
    }
    return p;
}

bool starts_triple(Number n) {
    const Number p = product(n);
    return p != 0 && product(n + p) == p && product(n + 2 * p) == p;
}

struct Search {
    bool four = false, exception = false, adjacent = false;

    bool done() const { return four && exception && adjacent; }

    void check(Number n, Number p) {
        if (!four && product(n + 3 * p) == p) {
            std::cout << "four " << n << ' ' << p << std::endl;
            four = true;
        }
        if (!exception && p % 36 != 0) {
            std::cout << "exception " << n << ' ' << p << std::endl;
            exception = true;
        }
        if (!adjacent && starts_triple(n + 1)) {
            std::cout << "gap " << n << " 1" << std::endl;
            adjacent = true;
        }
    }

    // x,y,z are the remaining product budgets. v and w are unconsumed
    // offsets for n+p and n+2p, including carries from the chosen suffix.
    void extend(Number p, Number n, Number place,
                Number x, Number y, Number z, Number v, Number w) {
        if (v == 0 && w == 0) {
            // All subsequent digits are common to the three numbers.
            if (x != y || y != z) return;
            if (x == 1) {
                check(n, p);
                return; // Skip further common leading ones.
            }
        }
        if (place >= 10000000000000000ULL || done()) return;
        for (Number d = 1; d <= 9; ++d) {
            const Number e = (v + d) % 10, f = (w + d) % 10;
            if (!e || !f || x % d || y % e || z % f) continue;
            extend(p, n + place * d, place * 10, x / d, y / e, z / f,
                   (v + d) / 10, (w + d) / 10);
        }
    }
};

int main() {
    // The largest candidate is below 10^16 and p <= 9^16. Even n+3p
    // fits in uint64_t. The divisibility-by-six filter is a search heuristic.
    std::set<Number> products{1};
    for (int i = 0; i < 16; ++i) {
        const auto previous = products;
        for (Number p : previous)
            for (Number d = 2; d <= 9; ++d) products.insert(p * d);
    }
    Search search;
    for (Number p : products) {
        if (p % 6 == 0) search.extend(p, 0, 1, p, p, p, p, 2 * p);
        if (search.done()) return 0;
    }
    return 1;
}
