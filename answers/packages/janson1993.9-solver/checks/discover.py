"""Print the recovered formulas and optionally export exact polynomial quotients."""

import argparse
import json

from inputs import plain, primed
from solver import exponential_tail, newton, solve


def report(name, equation, degree):
    (f, a, g), (slope, row, quotient) = solve(equation)
    print(name)
    print(f"g(r,d) = ({f.alpha})^r ({f.beta})^d", end=" ")
    print(" ".join(f"({u}r-{v}d)!^{sign}" for (u, v), sign in f.linear()))
    print("V(0)=1, W=z V', A =", a, "= 0")
    tail = exponential_tail(a)
    if tail:
        c, u = tail
        print(f"[z^n] V = ({u})^n {c}! / (n+{c})!")
    print("G =", g)
    print("answer = g(r,d) [z^d] V^(2r-d) G")
    print(f"leading coefficient in r = ({2*slope})^d / d!")
    for i, values in enumerate(newton(a, g, degree)):
        print(f"d={i} in binom(2r-d,k) basis:", ", ".join(map(str, values)))
    print("normalized recurrence by (column change, downward shift)")
    for key, p in row.items():
        print(key, p.as_expr())
    print("zero remainder, quotient degree", quotient.total_degree())
    return {"relation": str(a), "multiplier": str(g), "scale": str(f),
            "variables": [str(x) for x in quotient.gens],
            "quotient": [[exponents, str(value)] for exponents, value in quotient.terms()]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=4, help="last diagonal to print")
    parser.add_argument("--export", help="new JSON file for the sparse quotient data")
    args = parser.parse_args()
    if args.degree < 0:
        parser.error("degree must be nonnegative")
    result = {key: report(key, equation, args.degree)
              for key, equation in (("ordinary", plain), ("primed", primed))}
    if args.export:
        with open(args.export, "x", encoding="utf-8") as stream:
            json.dump(result, stream, ensure_ascii=False, indent=2)
            stream.write("\n")
