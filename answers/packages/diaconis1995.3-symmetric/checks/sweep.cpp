// Degree layers of a projected power sum product, with a signed sum of line sweeps.
// Each input record gives m, q, the m row sums and the q column sums.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Index = std::size_t;
using Caps = std::vector<Index>;
using Layer = std::vector<mpz_class>;

struct Box {
    const Caps& cap;
    Index pivot;
    Caps stride;
    Index size = 1;

    Box(const Caps& c, Index i) : cap(c), pivot(i), stride(c.size(), 0) {
        for (Index j = 0; j < c.size(); ++j) {
            if (j == i) continue;
            stride[j] = size;
            if (size > std::numeric_limits<Index>::max() / (c[j]+1))
                throw std::overflow_error("Projected box exceeds index range");
            size *= c[j]+1;
        }
    }

    // Map a pivot-deleted index back to the common reference array at this degree.
    template <class Visit>
    void visit(Index degree, const Box& ref, Visit f) const {
        for (Index i = 0; i < size; ++i) {
            Index sum = 0, flat = 0;
            for (Index j = 0; j < cap.size(); ++j) {
                if (j == pivot) continue;
                const Index t = (i/stride[j]) % (cap[j]+1);
                sum += t;
                flat += t*ref.stride[j];
            }
            if (sum <= degree && degree-sum <= cap[pivot])
                f(i, flat+(degree-sum)*ref.stride[pivot]);
        }
    }

    void scan(Layer& a) const {
        for (Index j = 0; j < cap.size(); ++j) {
            if (j == pivot) continue;
            const Index step = stride[j], block = step*(cap[j]+1);
            for (Index start = 0; start < size; start += block) {
                for (Index h = 0; h < step; ++h) {
                    const Index first = start+h;
                    if (j > pivot) {
                        for (Index b = 1; b <= cap[j]; ++b)
                            a[first+b*step] += a[first+(b-1)*step];
                    } else {
                        mpz_class acc = 0;
                        for (Index b = cap[j]+1; b > 0; --b) {
                            auto& x = a[first+(b-1)*step];
                            x.swap(acc);
                            acc += x;
                        }
                    }
                }
            }
        }
    }
};

mpz_class estimate(const Caps& r, const Caps& c) {
    mpz_class product = 1, sum = 0;
    for (Index v : c) product *= v+1;
    for (Index v : c) sum += product/(v+1);
    const Index largest = *std::max_element(c.begin(), c.end());
    return c.size()*(product/(largest+1)+(r.size()-2)*sum);
}

mpz_class sweep(Caps& r, Caps& c, bool automatic) {
    if (r.size() <= 1 || c.size() <= 1) return 1;
    if (automatic && estimate(c,r) < estimate(r,c)) r.swap(c);
    const Index q = c.size();
    const Index biggest = std::max_element(c.begin(), c.end())-c.begin();
    const Box ref(c,biggest);
    Layer a(ref.size);
    Index degree = r.front();
    ref.visit(degree, ref, [&](Index i, Index) { a[i] = 1; });
    for (Index row = 1; row+1 < r.size(); ++row) {
        Layer next(ref.size);
        for (Index i = 0; i < q; ++i) {
            const Box b(c,i);
            Layer work(b.size);
            b.visit(degree, ref, [&](Index t, Index k) { work[t] = a[k]; });
            b.scan(work);
            b.visit(degree+r[row], ref, [&](Index t, Index k) {
                if (i%2) next[k] -= work[t];
                else next[k] += work[t];
            });
        }
        degree += r[row];
        a.swap(next);
    }
    mpz_class answer = 0;
    for (const auto& x : a) answer += x;
    return answer;
}

std::uint64_t read(Caps& x, std::int64_t len) {
    if (len < 0) throw std::invalid_argument("Negative dimension");
    std::uint64_t total = 0;
    for (std::int64_t i = 0; i < len; ++i) {
        std::int64_t v;
        if (!(std::cin >> v) || v < 0) throw std::invalid_argument("Invalid margin");
        if (static_cast<std::uint64_t>(v) >= std::numeric_limits<Index>::max()-total)
            throw std::overflow_error("Total exceeds index range");
        if (v) x.push_back(static_cast<Index>(v));
        total += v;
    }
    return total;
}

int main(int argc, char** argv) {
    try {
        if (argc > 2 || (argc == 2 && std::string(argv[1]) != "--as-given"))
            throw std::invalid_argument("Optional argument is --as-given");
        std::int64_t m, q;
        while (std::cin >> std::ws && !std::cin.eof()) {
            if (!(std::cin >> m >> q)) throw std::invalid_argument("Invalid dimensions");
            Caps rows, cols;
            const auto tr = read(rows,m), tc = read(cols,q);
            if (tr != tc) std::cout << "0\n";
            else std::cout << sweep(rows,cols,argc == 1) << '\n';
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
