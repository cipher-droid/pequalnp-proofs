"""Cross-check every graph6 representative on stdin against the literal template."""

import argparse
import sys
from multiprocessing import Pool
from time import monotonic

from repair_bench import compare


def decode_graph6(n: int, line: bytes) -> int:
    """Decode one short graph6 record into the project's lower-triangular mask."""
    edge_bits = n * (n - 1) // 2
    record = line.rstrip(b"\r\n")
    assert len(record) == 1 + (edge_bits + 5) // 6 and record[0] == 63 + n
    mask = 0
    for j, symbol in enumerate(record[1:]):
        value = symbol - 63
        assert 0 <= value < 64
        for bit in range(6):
            i = 6 * j + bit
            if value & (1 << (5 - bit)):
                assert i < edge_bits
                mask |= 1 << i
    return mask


def check_one(pair: tuple[int, int]) -> int:
    """Return the number of checked transitions or raise on any mismatch."""
    return compare(*pair)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=range(1, 11))
    parser.add_argument("--expected", type=int, required=True)
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=2)
    args = parser.parse_args()
    if args.expected <= 0:
        parser.error("expected count must be positive")
    pairs = ((args.n, decode_graph6(args.n, line)) for line in sys.stdin.buffer)
    start = monotonic()
    total = points = 0
    with Pool(processes=args.workers) as pool:
        for total, transitions in enumerate(pool.imap(check_one, pairs, chunksize=64), 1):
            points += transitions
            if total % 20000 == 0:
                print(f"checked={total} n={args.n} elapsed={monotonic() - start:.1f}s", flush=True)
    assert total == args.expected, (total, args.expected)
    print(f"PASS n={args.n} representatives={total} transitions={points} wall={monotonic() - start:.2f}s")


if __name__ == "__main__":
    main()
