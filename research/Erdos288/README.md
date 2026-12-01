# Two harmonic intervals with an integer total

**Lean theorem.** For disjoint positive intervals [a,b] and [c,d] in this
order, an integer sum of their reciprocal sums forces **d−c < b−a**.
The full proof is `HarmonicIntervals.earlier_strictly_longer` in
`Separation.lean`. Its axiom audit lists propext, Classical.choice and
Quot.sound. The proof is independent of the C++ search.

Write H(a,b) for 1/a + … + 1/b with positive integer endpoints. For
a ≤ b < c ≤ d and H(a,b)+H(c,d) an integer, suppose the earlier interval
has at most as many terms as the later one. Then the later interval
has at most 4,096 terms. The theorem `HarmonicIntervals.short_cutoff`
in `ShortLower.lean` proves this bound in Lean.

The exhaustive C++ and Python calculation finds **seven** unordered
interval pairs when both intervals have at most 4,096 terms. The starting
points and endpoints have no prescribed upper bound. See `solutions-4096.txt`.
Each of the three disjoint pairs has a strictly longer earlier interval.
Taken with the Lean bound, the calculation excludes the entire disjoint
case in which the earlier interval is shorter or equally long.

## Reproduce the exhaustive calculation

```sh
c++ -O3 -std=c++17 search_lengths.cpp -o search_lengths
./search_lengths 4096 > candidates.txt
python3 verify_candidates.py candidates.txt
```

The smaller starting point is at most twice the maximum length. For nearby
intervals the program encloses each sum by rounding each reciprocal down
at scale 2^58 and adding a rigorous upper error bound. For a remote interval
it brackets the start using monotonicity and the even powers in the expansion
around its midpoint. The floating-point estimate selects a starting guess.
The bracketing tests use integer enclosures. Prime-modulus tests exclude
unequal rational sums when the denominators are invertible. The Python
verifier applies one independent modulus, then adds exact fractions for
the survivors. At length 4,096 the program examined 18,633,905 eligible
first intervals and wrote 6,345 candidate lines.

## Long earlier intervals

A second exact search covers every separated pair whose earlier right endpoint
is at most 10,000,000 and whose later length is at most 16. The later endpoints
have no fixed cutoff. The only solutions have later length one, with earlier
intervals [1,3], [2,3] and [3,6] and respective later starts 6, 6 and 20.

```sh
c++ -O3 -std=c++17 search_earlier_endpoint.cpp -o search_earlier_endpoint
./search_earlier_endpoint 10000000 16 > candidates.txt
python3 verify_candidates.py candidates.txt
```

A valid earlier sum lies within v/(b+1) below an integer, for later length v
and earlier endpoint b. Fixed-point enclosures at scale 2^110 identify every
eligible earlier interval. The program brackets the later starting point with
the checked harmonic-mean bounds, filters modulo two primes, and passes the
survivors to the exact fraction verifier. Two independent bracketing rules
agreed on all three candidates. The wider rule checked 7,914,888,745 later
candidates; the ceiling formula checked 779,871,809. Both found 93,117,293
eligible combinations of earlier interval and integer total. An extended run for later lengths 1 or 2 produced the same three pairs through an earlier right endpoint of 50,000,000. A run for later lengths through 64 and earlier endpoints through 1,000,000 also produced the same three pairs. The latter examined 37,259,460 eligible lower combinations and 1,237,727,738 later candidates.

## Recovering endpoint information from the reduced denominator

For a block starting at c of length K+1, let D denote the reduced denominator
of its reciprocal sum, and let L(K) be the least common multiple of 1 through
K (with L(0)=1). Every term of the block divides lcm(D,L(K)). Consequently

```text
c(c+1)…(c+K) divides K! × lcm(D,L(K)).
```

In particular c^(K+1) is at most the right-hand side. For an integer sum of
two blocks, their reduced denominators agree. This gives an explicit upper
bound for the later start from the earlier sum and the later length alone.
After adjoining the small prime powers from both lengths, the least common
multiples of the two blocks agree. These statements are kernel-checked in
`LcmRecovery.lean` and `IntervalCancellation.lean`.

The factor cancelled from the raw harmonic fraction is periodic in c for
each fixed length K+1. One valid period is K! × L(K); this follows in
`PeriodicCancellation.lean` from the divisibility bound and congruences
for the raw product and numerator. For background on the product divided
by the least common multiple of consecutive integers, see the work of
[Farhi and Kane](https://arxiv.org/abs/0808.1507).

For length two the denominator is c(c+1), and the square of the earlier
numerator is 1 modulo that denominator. For length three the denominator
is c(c+1)(c+2) divided by 2 if c is even and by 1 if c is odd.
These special cases are proved in `UpperTwo.lean` and `UpperThree.lean`.
For length four, the cancellation factor is 18 when c is 3 modulo 9,
6 when c is 0 or 6 modulo 9, and 2 otherwise. Length five has an
explicit 36-entry table. Both formulas hold for every positive start,
as proved in `ShortPeriods.lean`. The least periods are exactly 9 and 36, respectively, as verified in `LeastPeriods.lean`.

## Reproduce the Lean results

From the pinned Left to Solve formal-conjectures Lake project, run
`sh /path/to/Erdos288/check.sh`. The length-eight classification is
independent of the C++ search. The other files show that every unlisted
solution has a multiple of eight in each interval, and give an explicit
condition under which the harmonic sum uniquely recovers its starting
point by rounding. The exact file `ShortLower.lean` proves the large-length
cutoff by combining a prime-matching argument with two binomial coefficients.

The finite part of the strict-length theorem uses binomial prime-factor
bounds for lengths 32 through 4,096, explicit large-prime witnesses for lengths
9 through 31, and the exact small-interval classification through length 8.
`TrialProducts.lean` verifies trial division up to the integer square root.
`Growth.lean` proves the additional restriction
(exp(n)−1)(a−1) ≤ u+v for lengths u,v and total n. In particular,
13a ≤ 7b+9 for a ≥ 2 in the strictly longer earlier case.
`UpperTwo.lean` gives a numerator-and-denominator test for a two-term later
interval starting at c. The earlier sum has denominator c(c+1).

The matching and valuation components are adapted from
[@MBimrose's R5](https://github.com/lefttosolve2/open-math-agents/pull/133603),
including the Kürschák framework credited to @ppleskov and collaborators.
The Sylvester–Schur proof is @senamakel's merged Erdős 683 variant.
Nayak previously analyzed the intersecting case. The full finiteness
question for arbitrary strictly longer earlier intervals remains open.
