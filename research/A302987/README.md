# 27,940 primes in OEIS A302987 beyond the published table

A302987 asks about primes $p$ for which $p+3$ divides $3^p+3$. Its published table contains 19 terms through 57,788,780,406,631. The file `certified-primes.txt` gives 26,918 distinct additional examples, sorted by value. The separate `Supplement/certified-primes.txt` contains 1,024 smaller examples from 363 periods. Two values occur in both files, giving 27,940 distinct primes in total. The smallest across both files is 165,063,347,281,927. The smallest in the fixed-period file is 2,009,108,328,223,069,778,059,694,405,431. The largest has 226 digits. There can be other terms between the listed values. Finiteness remains open. [OEIS entry](https://oeis.org/A302987) and [published table](https://oeis.org/A302987/b302987.txt).

## A further 5,935 distinct primes

The three data files together contain **33,875 distinct verified primes** above
the final value in the published OEIS table. The third file,
`additional-periods.txt`, lists 5,935 examples disjoint from both earlier
files, spread across 1,334 multiplicative orders. Each line gives the prime
and the exact order of −9 modulo (p+3)/2. To recheck the primes, their
defining divisibility, all the orders, and distinctness, run
`python3 verify_additional.py` with python-flint installed.

The additional search uses small prime factors with compatible orders
and enumerates their products through a half-modulus of 10^35.
It includes prime powers where the order stays the same. With
SymPy and python-flint installed, the calculation can be reproduced with

```sh
c++ -O3 -std=c++17 sieve_orders.cpp -o sieve_orders
./sieve_orders 12000000 350000 > orders.txt
python3 generate_additional.py orders.txt > reproduced.txt
cmp additional-periods.txt reproduced.txt
```

## How to construct the examples

Take the odd number $D=28665$. Find odd prime factors of $9^D+1$, form squarefree products $m$ of these factors, and retain the products with $m\equiv2\pmod D$. Put $p=2m-3$ and test whether it is prime. To enumerate products, split the primes into two lists and pair subset products with residues whose product is 2 modulo $D$.

The 34 prime factors in this search and the full enumeration are in `generate_period.py`. The generator keeps products for which the least positive exponent $d$ satisfying $(-9)^d\equiv1\pmod m$ is exactly 28,665.

The test works because $m-2$ is an odd multiple of $D$. Hence $9^{m-2}\equiv-1\pmod m$. Since $3^{p-1}=9^{m-2}$, the odd number $m$ divides $3^p+3$. This sum is even, so $2m=p+3$ divides it.

## Verification

Run `python verify_results.py` with `python-flint` installed. The script uses FLINT's rigorous primality test, checks the original divisibility by modular exponentiation, and checks the common construction separately. Every number in the data file passed the primality and divisibility tests. [FLINT primality documentation](https://flintlib.org/doc/fmpz/fmpz_is_prime.html).

The public standalone Lean file `Examples.lean` (locally split into `PrattCertificates.lean` and `CertifiedExamples.lean`) verifies 96 examples using recursive Lucas–Pratt certificates and binary modular exponentiation. It imports the original Left to Solve statement. The primality verifier follows the A402459.R1.H1 and Erdős 473 proofs in the desk's library.

## Further proofs

The Lean files also prove the following results.

- Every prime divisor of $(p+3)/2$ for $p>7$ is 1 or 5 modulo 24. Consequently $p$ is 7 or 47 modulo 48.
- For odd $m\ge5$ satisfying $m\mid9^{m-2}+1$, the order of $-9$ modulo $m$ is either 1, 3, or a number divisible by at least two different primes. The first two cases have exactly $m=5,365$, respectively.
- Every squarefree $m$ satisfying the same divisor condition has infinitely many larger squarefree multiples satisfying it. This follows by constructing a fresh prime divisor of $3^{4(m-2)}-1$ with order exactly $4(m-2)$. The larger modulus has exact period $m-2$, so even mixed extension periods are unbounded before imposing the primality of $2m-3$.

- For every cutoff $B$, only finitely many sequence primes have fewer than two distinct prime factors of $(p+3)/2$ above $B$. The proof gives an explicit upper bound for all those exceptions.

Run `sh check.sh` from a Lean environment with Mathlib and the Left to Solve module `OMAStatements.S_oeis_a302987` available on the Lean path.


The supplemental Lean proof constructs a finite set of 1,024 members of A302987 and proves its cardinality in the kernel. Run `sh Supplement/check.sh` from the same Lean environment. Every supplemental example has a recursive Lucas–Pratt certificate. The fixed-period generator was independently rerun and reproduced the entire 26,918-entry list exactly.
