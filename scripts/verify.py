"""Recheck examples using decimal strings, separately from the search and Lean."""
from math import prod
from pathlib import Path
import sys


def product(n):
    return prod(map(int, str(n)))


def check(start, length):
    n = start
    step = product(start)
    if start <= 0 or step == 0:
        raise ValueError(f"invalid start {start}")
    for _ in range(length):
        if product(n) != step:
            raise ValueError(f"chain failed at {n} from {start}")
        n += step
    return step


def is_triple(n):
    p = product(n)
    return p > 0 and product(n+p) == p == product(n+2*p)


def scale(n):
    return int(f"25{n}1")


def verify_families():
    four, exception, pair = 9841111165832171, 8777211182711186, 9977411231157611
    for k in range(21):
        actual = (check(four, 4), check(exception, 3), check(pair, 3), check(pair+1, 3))
        expected = tuple(p * 10**k for p in (2903040, 29503488, 20003760, 40007520))
        if actual != expected or actual[1] % 36 != 12:
            raise ValueError(f"product mismatch at iteration {k}")
        four, exception = scale(four), scale(exception)
        pair = 10 * scale(pair // 10) + 1
    print("Verified the seeds and 20 iterations of each construction.")


def verify_table(path):
    rows = [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    if [i for i, _ in rows] != list(range(1, 10001)):
        raise ValueError("Expected the first 10,000 indexed starts.")
    starts = [m for _, m in rows]
    if starts[-1] != 1538351994 or any(a >= b for a, b in zip(starts, starts[1:])):
        raise ValueError("Unexpected version or order of the OEIS table.")
    if [n for n in range(1, 1000001) if is_triple(n)] != [n for n in starts if n <= 1000000]:
        raise ValueError("Mismatch in the first million integers.")
    for m in starts:
        p = check(m, 3)
        if p % 36 or product(m + 3*p) == p:
            raise ValueError(f"Unexpected witness in reference data at {m}")
    gap, first = min((b-a, a) for a, b in zip(starts, starts[1:]))
    print(f"OEIS reference check passed. Minimum listed gap {gap} at {first}.")


if __name__ == "__main__":
    verify_families()
    if len(sys.argv) == 2:
        verify_table(sys.argv[1])
