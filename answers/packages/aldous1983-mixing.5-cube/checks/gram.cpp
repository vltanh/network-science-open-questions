#include <cstdint>
#include <cstdlib>
#include <vector>
#include <algorithm>

// Returns max row sum of absolute coordinate defects.
// L has integer real and imaginary parts X and Y and scale 2^19.
// A has integer real and imaginary parts U and V and scale 36 * 2^30.
// The defect is (31/32) I - A - L L*, scaled by 36 * 2^38.
using Z = std::int64_t;
using I = std::int32_t;

template<bool Complex>
Z gram(int n, const Z* U, const Z* V, const I* X, const I* Y) {
    if (n < 1 || n > 5000) return -1;
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
        int p = i*n+j;
        if (U[p] > (Z(1)<<37) || U[p] < -(Z(1)<<37)
            || V[p] > (Z(1)<<37) || V[p] < -(Z(1)<<37)
            || X[p] > (1<<20) || X[p] < -(1<<20)
            || Y[p] > (1<<20) || Y[p] < -(1<<20)) return -1;
        if (i < j && (X[p] || Y[p])) return -1;
        if (!Complex && (V[p] || Y[p])) return -1;
    }
    constexpr Z bound = Z(36) << 38;
    std::vector<Z> sums(n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            Z re = 0, im = 0;
            for (int k = 0; k <= j; ++k) {
                re += Z(X[i*n+k]) * X[j*n+k];
                if (Complex) {
                    re += Z(Y[i*n+k]) * Y[j*n+k];
                    im += Z(Y[i*n+k]) * X[j*n+k] - Z(X[i*n+k]) * Y[j*n+k];
                }
            }
            Z residual = std::abs((i==j ? 31*bound/32 : 0) - 256*U[i*n+j] - 36*re)
                          + std::abs(256*V[i*n+j] + 36*im);
            if (residual >= bound) return -1;
            sums[i] += residual;
            if (i != j) sums[j] += residual;
        }
    }
    return *std::max_element(sums.begin(), sums.end());
}

extern "C" Z residual(int n, const Z* u, const Z* v, const I* x, const I* y, int complex) {
    return complex ? gram<true>(n,u,v,x,y) : gram<false>(n,u,v,x,y);
}
