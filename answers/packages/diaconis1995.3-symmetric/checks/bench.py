"""Fresh-process elapsed time and peak resident memory on Linux."""

import hashlib
from math import comb
from pathlib import Path
import resource
import subprocess
import sys
from time import perf_counter

from verify import record


def two_columns(rows, c):
    q = len(rows)
    total = 0
    for mask in range(1 << q):
        left = c-sum(d+1 for i,d in enumerate(rows) if mask >> i & 1)
        if left >= 0:
            total += (-1)**mask.bit_count() * comb(left+q-1, q-1)
    return total


def worker(name, cmd, r, c, expected):
    line = record(r, c)
    start = perf_counter()
    raw = subprocess.check_output(cmd, input=line, text=True).strip()
    seconds = perf_counter()-start
    kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    digest = hashlib.sha256(raw.encode("ascii")).hexdigest()
    if (digest if isinstance(expected, str) else int(raw)) != expected:
        raise ArithmeticError(f"Unexpected answer for {name}, digest {digest}")
    print(f"{name} N={sum(r)} answer={expected} digits={len(raw)} seconds={seconds:.3f} KiB={kib}")


def tasks(exe):
    small_r, small_c = (10,62,13,11,39), (65,25,45)
    wide = (2419,1535,907,617,2897,1625)
    return [
        ("artificial", [exe], small_r, small_c, 239382173),
        ("hair-eye", [exe], (220,215,93,64), (108,286,71,127), 1225914276768514),
        ("artificial-x10", [exe], tuple(10*v for v in small_r), tuple(10*v for v in small_c),
         11292997730099231),
        ("two-columns", [exe], wide, (3101,6899), two_columns(wide,3101)),
        ("mixed", [sys.executable, "-B", Path(__file__).with_name("powers.py")],
         (1,2,3)*600, (3,)*1200, "b5bbf6ef1e5113d50f3666046fafc301282f0878b6c18f93e6e50f37abf91266"),
        ("four", [sys.executable, "-B", Path(__file__).with_name("bounded.py")],
         (2,3,3,4)*24, (4,4,4)*24, "8e0f81a56ab00f3e0d1c0e4c53483777ba9ce80824f78f9309f482f808f8d8eb")
    ]


if __name__ == "__main__":
    sys.set_int_max_str_digits(0)
    cases = tasks(Path(sys.argv[1]).resolve())
    if len(sys.argv) == 3:
        worker(*cases[int(sys.argv[2])])
    else:
        for i in range(len(cases)):
            subprocess.run([sys.executable, "-B", __file__, sys.argv[1], str(i)], check=True)
