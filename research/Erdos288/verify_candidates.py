"""Evaluate every surviving interval pair with exact rational arithmetic."""
import sys
from array import array
from fractions import Fraction
from pathlib import Path


def harmonic(start, length):
    return sum((Fraction(1, i) for i in range(start, start + length)), Fraction())


def inverse_prefix(prime):
    inverses = array("I", [0]) * prime
    prefix = array("I", [0]) * prime
    inverses[1] = 1
    for i in range(1, prime):
        if i > 1:
            inverses[i] = prime - (prime // i) * inverses[prime % i] % prime
        if i * inverses[i] % prime != 1:
            raise ArithmeticError("Noninvertible entry in the modular verification table.")
        prefix[i] = (prefix[i - 1] + inverses[i]) % prime
    return prefix


def residue(prefix, a, length):
    prime = len(prefix)
    start = a % prime
    if start == 0 or start + length > prime:
        return None
    return (prefix[start + length - 1] - prefix[start - 1]) % prime


def exact_pairs(path):
    solutions = set()
    prefix = inverse_prefix(1_000_003)
    for line in path.read_text().splitlines():
        marker, *fields = line.split()
        if marker != "C" or len(fields) != 5:
            raise ValueError(f"Invalid candidate: {line}")
        a, u, c, v, n = map(int, fields)
        if min(a, u, c, v, n) <= 0:
            raise ValueError(f"Nonpositive parameter: {line}")
        first = residue(prefix, a, u)
        second = residue(prefix, c, v)
        if first is not None and second is not None and (first + second - n) % len(prefix):
            continue
        if harmonic(a, u) + harmonic(c, v) == n:
            pair = tuple(sorted(((a, a + u - 1), (c, c + v - 1))))
            solutions.add((pair, n))
    return sorted(solutions)


if __name__ == "__main__":
    for pair, value in exact_pairs(Path(sys.argv[1])):
        print(f"{pair[0]} and {pair[1]} sum to {value}")
