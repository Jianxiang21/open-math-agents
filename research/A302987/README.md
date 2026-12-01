# 10,000 primes in OEIS A302987 beyond the published table

A302987 asks about primes $p$ for which $p+3$ divides $3^p+3$. Its published table contains 19 terms through 57,788,780,406,631. The file `certified-primes.txt` gives 10,000 distinct additional examples, sorted by value. The smallest in this file is 2,009,108,328,223,069,778,059,694,405,431. The largest has 220 digits. There can be other terms between the listed values. Finiteness remains open. [OEIS entry](https://oeis.org/A302987) and [published table](https://oeis.org/A302987/b302987.txt).

## How to construct the examples

Take the odd number $D=28665$. Find odd prime factors of $9^D+1$, form squarefree products $m$ of these factors, and retain the products with $m\equiv2\pmod D$. Put $p=2m-3$ and test whether it is prime. To enumerate products, split the primes into two lists and pair subset products with residues whose product is 2 modulo $D$.

The test works because $m-2$ is an odd multiple of $D$. Hence $9^{m-2}\equiv-1\pmod m$. Since $3^{p-1}=9^{m-2}$, the odd number $m$ divides $3^p+3$. This sum is even, so $2m=p+3$ divides it.

## Verification

Run `python verify_results.py` with `python-flint` installed. The script uses FLINT's proof-producing primality test, checks the original divisibility by modular exponentiation, and checks the common construction separately. Every number in the data file passed the primality and divisibility tests. [FLINT primality documentation](https://flintlib.org/doc/fmpz/fmpz_is_prime.html).

The standalone Lean file `Examples.lean` verifies 96 examples using recursive Lucas–Pratt certificates and binary modular exponentiation. It imports the original Left to Solve statement. The primality verifier follows the A402459.R1.H1 and Erdős 473 proofs in the desk's library.
