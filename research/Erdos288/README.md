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
