"""Enumerate the fixed set of squarefree products used in the A302987 search."""
from collections import defaultdict
from math import gcd, lcm
from pathlib import Path
from flint import fmpz


PERIOD = 28_665
PERIOD_PRIMES = (3, 5, 7, 13)
FACTORS = (
    29, 53, 73, 197, 1181, 2549, 2857, 4201, 5881, 7561, 10781, 15289,
    16493, 16661, 29401, 29641, 65521, 76441, 176401, 214033, 229321,
    305761, 325729, 530713, 1180369, 3663241, 47763361, 94373861,
    109688713, 251325313, 4795973261, 271722723752757889,
    452808441334403281,
    563920755493974354012062097199694635409966586035902917973392670446241,
)


def local_order(prime):
    """Return the least positive exponent d with (-9)^d = 1 modulo prime."""
    if not fmpz(prime).is_prime() or gcd(prime, PERIOD) != 1:
        raise ValueError(f"Invalid factor {prime}.")
    if pow(-9, PERIOD, prime) != 1:
        raise ValueError(f"The order modulo {prime} does not divide {PERIOD}.")
    order = PERIOD
    for factor in PERIOD_PRIMES:
        while order % factor == 0 and pow(-9, order // factor, prime) == 1:
            order //= factor
    return order


def subset_products(factors):
    """Track the residue, integer product, and least common multiple of orders."""
    products = [(1, 1, 1)]
    for prime, order in factors:
        products += [
            (residue * prime % PERIOD, product * prime, lcm(old_order, order))
            for residue, product, old_order in products
        ]
    return products


def generate():
    factors = [(prime, local_order(prime)) for prime in FACTORS]
    middle = len(factors) // 2
    right = defaultdict(list)
    for residue, product, order in subset_products(factors[middle:]):
        right[residue].append((product, order))

    values = []
    for residue, product, order in subset_products(factors[:middle]):
        complement = 2 * pow(residue, -1, PERIOD) % PERIOD
        for partner, other_order in right[complement]:
            if lcm(order, other_order) != PERIOD:
                continue
            candidate = fmpz(2 * product * partner - 3)
            if candidate.is_probable_prime() and candidate.is_prime():
                values.append(int(candidate))
    return sorted(values)


if __name__ == "__main__":
    values = generate()
    expected_path = Path(__file__).with_name("certified-primes.txt")
    expected = [int(line) for line in expected_path.read_text().splitlines()]
    if values != expected:
        raise SystemExit(f"The {len(values):,} generated values differ from {expected_path}.")
    print(f"Regenerated all {len(values):,} primes from the {len(FACTORS)} specified factors.")
