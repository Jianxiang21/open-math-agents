"""Enumerate admissible periods and write the additional A302987 examples."""
import math
import sys
from collections import defaultdict
from pathlib import Path

import sympy
from flint import fmpz

MAX_PERIOD = 350_000
MAX_HALF = 10**35


def allowed_factors(path):
    groups = defaultdict(set)
    for line in path.read_text().splitlines():
        prime, order = map(int, line.split())
        groups[order].add(prime)
    for order in range(1, 150, 2):
        value = int(sympy.cyclotomic_poly(4*order, 3))
        for factor in sympy.factorint(value, limit=6000):
            q = int(factor)
            if q <= 2 or not sympy.isprime(q) or pow(-9, order, q) != 1:
                continue
            if all(pow(-9, order//r, q) != 1 for r in sympy.primefactors(order)):
                groups[order].add(q)
    groups[1].add(5)
    return groups


def discover(groups):
    max_power = {}
    pool = defaultdict(list)
    for order, primes in groups.items():
        for q in primes:
            power = q*q
            while power <= MAX_HALF and pow(-9, order, power) == 1:
                max_power[q] = power
                power *= q
        for period in range(order, MAX_PERIOD+1, 2*order):
            pool[period].extend((q, order) for q in primes if math.gcd(q, period) == 1)

    hits = {}
    for period, factors in sorted(pool.items()):
        if period != 1 and len(factors) < 2:
            continue
        factors.sort()

        def visit(index, modulus, order):
            if modulus >= 5 and order == period and modulus % period == 2 % period:
                p = 2*modulus-3
                if p not in hits and fmpz(p).is_prime():
                    if (pow(3, p, p+3)+3) % (p+3):
                        raise ArithmeticError(f"Failed divisibility for {p}")
                    hits[p] = period
            for j in range(index, len(factors)):
                q, q_order = factors[j]
                if q*modulus > MAX_HALF:
                    break
                power = q
                joint_order = math.lcm(order, q_order)
                while power <= max_power.get(q, q) and modulus*power <= MAX_HALF:
                    visit(j+1, modulus*power, joint_order)
                    power *= q

        visit(0, 1, 1)
    return hits


if __name__ == "__main__":
    directory = Path(__file__).resolve().parent
    previous = set()
    for path in (directory/"certified-primes.txt", directory/"Supplement"/"certified-primes.txt"):
        previous.update(map(int, path.read_text().split()))
    hits = discover(allowed_factors(Path(sys.argv[1])))
    for p, order in sorted(hits.items()):
        if p > 57_788_780_406_631 and p not in previous:
            print(p, order)
