"""Verify the published A302987 examples using python-flint."""
from pathlib import Path
from flint import fmpz


def verify(path):
    numbers = [int(line) for line in path.read_text().splitlines()]
    if len(numbers) != 10_000 or numbers != sorted(set(numbers)):
        raise ValueError("The data must contain 10,000 distinct primes in ascending order.")
    if numbers[0] <= 57_788_780_406_631:
        raise ValueError("A value falls within the published OEIS table's range.")

    period = 28_665
    for p in numbers:
        value = fmpz(p)
        modulus = value + 3
        half = modulus // 2
        if not value.is_prime():
            raise ValueError(f"Primality check failed for {p}.")
        if (pow(fmpz(3), p, modulus) + 3) % modulus:
            raise ValueError(f"Divisibility check failed for {p}.")
        if half % period != 2 or (pow(fmpz(9), period, half) + 1) % half:
            raise ValueError(f"The common construction failed for {p}.")

    print(f"Verified {len(numbers):,} primes, each with p+3 dividing 3^p+3.")
    print(f"Smallest listed here: {numbers[0]}")
    print(f"Largest listed here ({len(str(numbers[-1]))} digits): {numbers[-1]}")


if __name__ == "__main__":
    verify(Path(__file__).with_name("certified-primes.txt"))
