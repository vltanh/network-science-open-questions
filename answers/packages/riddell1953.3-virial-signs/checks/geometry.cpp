// Integer interval certificates for three unit balls. Compile with
// g++ -std=c++17 -O3 -ftrapv checks/geometry.cpp -o geometry
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

#ifdef NDEBUG
#error This certificate requires assertions
#endif

namespace {
using std::int64_t;
using wide = __int128_t;
constexpr int64_t Q = int64_t(1) << 54;
int64_t narrow(wide x) {
    assert(x >= -wide(std::numeric_limits<int64_t>::max()) &&
           x <= wide(std::numeric_limits<int64_t>::max()));
    return static_cast<int64_t>(x);
}
int64_t floor_div(wide a, int64_t b) {
    assert(b > 0);
    return narrow(a >= 0 ? a / b : -((-a + b - 1) / b));
}
int64_t ceil_div(wide a, int64_t b) { return -floor_div(-a, b); }
struct I {
    int64_t lo, hi;
    I(int n = 0) : lo(narrow(wide(n) * Q)), hi(lo) {}
    I(int64_t a, int64_t b) : lo(a), hi(b) { assert(a <= b); }
};
I frac(int64_t n, int64_t d) { return {floor_div(wide(n) * Q, d), ceil_div(wide(n) * Q, d)}; }
I operator+(I a, I b) { return {narrow(wide(a.lo) + b.lo), narrow(wide(a.hi) + b.hi)}; }
I operator-(I a, I b) { return {narrow(wide(a.lo) - b.hi), narrow(wide(a.hi) - b.lo)}; }
I operator*(I a, I b) {
    wide l = wide(a.lo) * b.lo, h = wide(a.hi) * b.hi;
    if (a.lo < 0 || b.lo < 0) {
        wide u = wide(a.lo) * b.hi, v = wide(a.hi) * b.lo;
        auto p = std::minmax({l, h, u, v});
        l = p.first;
        h = p.second;
    }
    return {floor_div(l, Q), ceil_div(h, Q)};
}
I operator/(I a, int d) { return {floor_div(a.lo, d), ceil_div(a.hi, d)}; }
I operator/(I a, I b) {
    assert(b.lo > 0);
    return {floor_div(wide(a.lo) * Q, a.lo >= 0 ? b.hi : b.lo),
            ceil_div(wide(a.hi) * Q, a.hi >= 0 ? b.lo : b.hi)};
}
I low(I a, I b) { return {std::min(a.lo, b.lo), std::min(a.hi, b.hi)}; }
I pos(I a) { return {std::max<int64_t>(0, a.lo), std::max<int64_t>(0, a.hi)}; }
I sq(I a) { return a * a; }
I fifth(I a) { return sq(sq(a)) * a; }

int64_t isqrt(int64_t x) {
    assert(x >= 0);
    wide n = wide(x) * Q;
    // The floating point estimate only seeds the integer square root.
    int64_t y = static_cast<int64_t>(std::sqrt(double(n)));
    while (wide(y) * y > n)
        --y;
    while (wide(y + 1) * (y + 1) <= n)
        ++y;
    assert(wide(y) * y <= n && n < wide(y + 1) * (y + 1));
    return y;
}
I root(I a) {
    assert(a.hi >= 0);
    return {isqrt(std::max<int64_t>(0, a.lo)), isqrt(a.hi) + 1};
}
I atan_inverse(int k) {
    I x = frac(1, k), t = x, z = 0;
    for (int j = 0; j < 12; ++j) {
        z = (j % 2 == 0) ? z + t / (2 * j + 1) : z - t / (2 * j + 1);
        t = t * x * x;
    }
    return z + I(0, t.hi);
}
const I pi = 16 * atan_inverse(5) - 4 * atan_inverse(239);
const I lens = frac(5, 16);

I acos_nonnegative(I x) {
    // arccos(x) = 4 arcsin(sqrt(z)). Here z <= 3/20.
    I z = pos(1 - root((1 + x) / 2)) / 2;
    assert(z.hi <= frac(3, 20).lo);
    static const std::vector<I> coeff = [] {
        std::vector<I> a;
        I t = 1;
        for (int i = 0; i < 14; ++i) {
            a.push_back(t / (2 * i + 1));
            t = (t * (2 * i + 1)) / (2 * i + 2);
        }
        return a;
    }();
    // Coefficients of arcsin(sqrt(z))/sqrt(z) lie between zero and one.
    I p(0, 2 * Q);
    for (int i = 13; i >= 0; --i)
        p = coeff[i] + z * p;
    return 4 * root(z) * p;
}
I angle(I a) {
    assert(a.lo <= Q && a.hi >= -Q);
    a.lo = std::max(a.lo, -Q);
    a.hi = std::min(a.hi, Q);
    if (a.lo >= 0)
        return acos_nonnegative(a);
    if (a.hi <= 0)
        return pi - acos_nonnegative(0 - a);
    return {acos_nonnegative(I(0, a.hi)).lo, (pi - acos_nonnegative(I(0, -a.lo))).hi};
}
I q(I t) { return sq(2 - t) * (4 + t) / 16; }

struct Patch {
    I volume, sector;
};

// Side lengths i/d >= max(j/d,k/d), at most two.
// The extension at i >= j+k majorizes volume on the adjoining cells.
Patch patch(int i, int j, int k, int d) {
    assert(i <= 2 * d && i >= std::max(j, k) && std::min(j, k) >= 0);
    assert(d <= 131072 && Q % d == 0);
    I t = frac(i, d), u = frac(j, d), r = frac(k, d);
    if (i >= j + k || i == 2 * d)
        return {q(t), 0};
    wide heron = wide(i + j + k) * (j + k - i) * (i + k - j) * (i + j - k);
    wide det = heron * d * d - wide(i) * i * j * j * k * k;
    if (det <= 0)
        return {wide(i) * i >= wide(j) * j + wide(k) * k ? q(t) : I(0), 0};
    I a = sq(t), b = sq(u), c = sq(r);
    I h2 = b * c - sq((b + c - a) / 2);
    I h = root(h2);
    auto arc = [h](I v, I x, I y, I z) {
        return v * angle(v * (y + z - x) / (4 * h * root(1 - x / 4)));
    };
    auto vertex = [](I x, I y, I z) {
        return angle((2 * (x + y - z) - x * y) / root(x * y * (4 - x) * (4 - y)));
    };
    I at = arc(t, a, b, c), au = arc(u, b, a, c), ar = arc(r, c, a, b);
    I d1 = vertex(a, b, c), d2 = vertex(a, c, b), d3 = vertex(b, c, a);
    I vol = (6 * pi - 2 * (d1 + d2 + d3) - (3 - a / 4) * at - (3 - b / 4) * au - (3 - c / 4) * ar +
             root(h2 - a * b * c / 4)) /
            (4 * pi);
    I sect = (d1 + (au + at - t * pi) / 2) / (2 * pi);
    return {low(q(t), pos(vol)), pos(sect)};
}

void print(const char *key, I a) {
    std::cout << key << "  [" << a.lo << ", " << a.hi << "] / " << Q << '\n';
}
void envelope(int m, int n) {
    // Integrate 3uv/2 over the clipped square, with u+v >= 1.
    I slack = 1;
    for (int i = 0; i < m; ++i) {
        I t = frac(i, m), v = frac(i + 1, m), sum = 0;
        for (int j = 1; j <= n; ++j)
            for (int k = n - j + 1; k <= n; ++k) {
                int64_t num = (j + k == n + 1) ? 12 * (j - 1) * (k - 1) + 8 * (j + k - 2) + 5
                                               : 6 * (2 * j - 1) * (2 * k - 1);
                I weight = frac(3 * num, 48LL * n * n * n * n);
                I vol = patch(n * i, (j - 1) * i, (k - 1) * i, n * m).volume;
                sum = sum + weight * pos(vol - lens);
            }
        slack = low(slack, lens * (q(v) - lens - (v - fifth(t)) * 11 / 100 + frac(1, 500)) - sum);
    }
    print("minimum envelope slack", slack);
    assert(slack.lo >= 0);
}

void opposite() {
    // Upper bound on the ratio of the contracted chord integral to q(t)^2.
    I loss = frac(1849, 100000);
    I D = root(3), r = 1;
    int n = 8192;
    for (int i = n; frac(i, n).lo < D.hi; ++i) {
        I t = frac(i, n), v = frac(i + 1, n);
        I R = root((4 - sq(t)) / 3), x = 1 / R;
        I ratio = loss * sq(R * R * R) * (9 - 4 * D * x * x * x + 3 * sq(sq(x))) / (12 - 4 * D) /
                  sq(q(v));
        r = low(r, frac(1, 4) - ratio);
    }
    print("minimum chord slack", r);
    assert(r.lo > 0);
}

void contacts(int n) {
    const I tau = frac(13, 50);
    auto x = [n](int i) { return frac(i, n); };
    auto w = [n](int i) { return frac(2 * i - 1, 2 * n * n); };
    auto at = [n](int j, int k) { return j * (n + 1) + k; };
    auto slice = [n, at](int i) {
        std::vector<Patch> data((n + 1) * (n + 1));
        for (int j = i + 1 - n; j <= n; ++j)
            for (int k = i + 1 - j; k <= n; ++k)
                data[at(j, k)] = patch(i, j, k, n);
        return data;
    };
    I H = 0, Hupper = 0, G = 0, E = 0, L = 0;
    std::vector<Patch> cur = slice(n);
    for (int i = n; i < 2 * n; ++i) {
        auto next = slice(i + 1);
        I t = x(i), v = x(i + 1), a = q(t), b = q(v);
        I loss = 0;
        for (int j = i + 1 - n; j <= n; ++j)
            for (int k = i + 1 - j; k <= n; ++k) {
                I u = x(j), r = x(k);
                auto upper = cur[at(j, k)];
                I gap = pos(a - upper.volume);
                I area = frac(1, n * n * (i + 1 == j + k ? 2 : 1));
                loss = loss + area * 3 * u * r * gap / (2 * t);
                I wt = 9 * w(i + 1) * w(j) * w(k) / 2;
                Hupper =
                    Hupper + wt * upper.sector * (j + k > i + 2 ? cur[at(j - 1, k - 1)].volume : a);
                if (j + k <= i + 3)
                    continue;
                I value = next[at(j, k)].volume;
                I z = wt * next[at(j - 1, k - 1)].sector * value;
                H = H + z;
                G = G + z * (q(r) - value / 2);
            }
        I extra = 0;
        for (int j = i + 2; j <= 2 * n; ++j) {
            I cap = patch(j - 1, i, n, n).volume;
            I side = pos(q(x(j)) - cap);
            extra = extra + w(j) * side;
            L = L + 3 * w(i + 1) * w(j) * pos(b - cap) * side * low(tau, b + side);
        }
        E = E + 3 * w(i + 1) * pos((v - frac(1, 2)) * a - extra) * loss;
        cur.swap(next);
    }
    print("H lower", H);
    print("H upper", Hupper);
    print("G lower", G);
    print("E upper", E);
    print("L lower", L);
    assert(H.lo >= frac(3026, 1000000).hi);
    assert(Hupper.hi <= frac(3114, 1000000).lo);
    assert(G.lo >= frac(983, 1000000).hi);
    assert(E.hi <= frac(1032, 1000000).lo);
    assert(L.lo >= frac(1482, 1000000).hi);
}
} // namespace

int main() {
    opposite();
    envelope(512, 128);
    contacts(512);
}
