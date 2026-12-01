"""Check the additional rows using FLINT primality and integer modular powers."""
from pathlib import Path
from flint import fmpz


def prime_divisors(n):
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            yield divisor
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        yield n


def verify(directory):
    previous = set()
    for path in (directory / "certified-primes.txt", directory / "Supplement" / "certified-primes.txt"):
        previous.update(map(int, path.read_text().split()))
    rows = [tuple(map(int, line.split())) for line in (directory / "additional-periods.txt").read_text().splitlines()]
    if [p for p, _ in rows] != sorted({p for p, _ in rows}):
        raise ValueError("The rows must be sorted by prime, with each prime occurring once.")
    for p, d in rows:
        m = (p + 3) // 2
        if p <= 57_788_780_406_631 or p in previous or not fmpz(p).is_prime():
            raise ValueError(f"Failed the range, distinctness, or primality test for {p}.")
        if (pow(3, p, p + 3) + 3) % (p + 3):
            raise ValueError(f"Failed the original divisibility condition for {p}.")
        if d < 1 or pow(-9, d, m) != 1 or any(pow(-9, d//q, m) == 1 for q in prime_divisors(d)):
            raise ValueError(f"Failed the exact multiplicative order test for {p} at {d}.")
    print(f"Verified {len(rows):,} additional primes across {len({d for _, d in rows}):,} periods.")
    print(f"Together the three files contain {len(previous)+len(rows):,} distinct primes beyond the OEIS table.")


if __name__ == "__main__":
    verify(Path(__file__).resolve().parent)
