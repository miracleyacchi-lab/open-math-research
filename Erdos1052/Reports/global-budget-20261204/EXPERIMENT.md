# Exact experiments with the two genuine sources

The experiment built every ordinary child of every reachable prime, including branches after a collision. Each distinct vertex was expanded once. This made it possible to compare supply multiplicities with the two final valuation budgets on the same data. The resulting proof that two weak inequalities suffice for exactness is in [PSEUDOFOREST_BALANCE.md](PSEUDOFOREST_BALANCE.md). The [new proof for a varying exceptional odd prime](VARIABLE_PRIME.md) uses an additional estimate for the possible leaves.

## Design and certificates

The odd-e grid comprises every pair with a=2s, odd 1 ≤ s ≤ 89, 5 not dividing s, 9 not dividing s, and all prime divisors of s equal to 1 or 3 modulo 8; e ranges over 1,7,…,91. There are 240 pairs. A second selection requires s>3 and all numerical hypotheses of the [exact H2 definition](../../Research/legacy/phase9/target_H2.txt), including its excluded divisibility classes for e. The remaining e values are 43,61,67,73,79. This gives 65 pairs; none is assumed to come from an actual solution. A high-growth selection requires in addition M₂ > 10000s² and retains 60. Here M₂ is the product of the ordinary parts of p+1 over *distinct* ordinary prime divisors of the binary source, even in a failed candidate.

The smaller independent rectangle uses every pair 1 ≤ a ≤ 32, 1 ≤ e ≤ 20. Its 640 rows include 629 with a collision and precisely three satisfying both weak inequalities: (a,e)=(2,1),(6,1),(18,4), giving 60, 87360 and the Wall number. Independently all five known numbers were factored and checked using the full prime-power definition. The numbers 6 and 90 lie outside this positive-5-exponent squarefree-ordinary family, respectively because their 5-adic valuation is zero and their 3-adic valuation equals 2. The two grids overlap. Their counts are not added as disjoint trials.

The [standard-library verifier](replay.py) checks integer products and recursive primality certificates in [the factor database](pseudoforest_factors.json). It verifies 1,148 complete integer factorizations, with 684 prime certificates above the base case 2. The largest certified prime has 153 bits. For each prime candidate p and each certified prime divisor r of p−1 it validates a Fermat witness b whose order modulo every prime factor of p includes the full r-primary part of p−1. Their product forces every prime dividing p to be at least p, proving p prime. This uses the complete factorization of p−1, checked recursively on smaller integers. SymPy was used to generate the certificate data. Reproduction requires only Python 3. The verifier also checks the exact leaf bounds and rational exponential estimates of the proof.

## Simultaneous failure and order of exposure

Depth zero counts both source factorizations. At the next step all vertices first discovered at depth zero are expanded, and so on. Two failures are simultaneous only if they arise at the same depth. An overshoot is B₂ > a+1 or B₅ > e at the indicated stage; terminal undersupply is reported separately. This convention gives reproducible results independently of the order in which vertices at a fixed depth are visited.

| Measurement | Full grid | Numerically H2-eligible | High M₂ |
|---|---:|---:|---:|
| Rows | 240 | 65 | 60 |
| Disjoint full closures reached from the two sources | 22 | 0 | 0 |
| Collision-free combined closure | 3 | 0 | 0 |
| Collision before first budget overshoot | 74 | 26 | 21 |
| Collision, with no budget overshoot at any depth | 124 | 39 | 39 |
| Collision simultaneous with first overshoot | 35 | 0 | 0 |
| Overshoot before first collision | 4 | 0 | 0 |
| Overshoot, with no ordinary collision | 1 | 0 | 0 |
| Neither collision nor overshoot | 2 | 0 | 0 |

Of the 65 selected cases, 63 have their first combined collision at depth 1. The two at depth 2 are (a,e)=(22,67) and (178,67). Every one of the 65 has B₅ < e. In 26 cases B₂ > a+1, in one B₂=a+1, and in 38 B₂ < a+1. All 60 high-growth rows have the prime 3 in both closures. Between 4 and 12 source occurrences reach this terminal, counted with multiplicity. The high s values are 17,19,33,41,43,51,57,59,67,73,83,89. These observations about 3 describe this finite selection. They do not establish that every large binary source must reach 3.

## Exact examples

- At (a,e)=(134,43), corresponding to the exceptional q=67, M₂=27323791021828661900630439384758156967. The combined closure has 45 labels, with 48 excess ordinary occurrences. Nine source occurrences reach 3. The two-source overlap is {3,7,11,13,17,31}; there are internal collisions in both sources as well. The final supplies are B₂=76 and B₅=14, leaving deficits 59 and 29. The first collision is already at depth 1, and neither budget overshoots.
- At (22,43), the ordinary binary closure is internally simple, while the five-source closure repeats ordinary labels. The two closures meet at 7. The first collision comes at depth 1 and a 2-budget overshoot at depth 2. The final budgets are 47 and 14 against targets 23 and 43.
- The actual source pair (22,4) gives two internally simple **disjoint** closures. The binary labels are {7,19,151,199,397,2113} and the five-source labels are {79,157,313}. The normalized abundancy A is exactly 5/4. The budgets are B₂=20 and B₅=5, compared with targets 23 and 4. Thus disjointness alone leaves an actual numerical obstruction. This row is a control outside H2.
- Another disjoint pair (22,1) has A=125/64, B₂=16, B₅=4, and M₂=210343. Its 5-budget overshoot first appears at depth 2. Its exponent e is again outside H2.

**Reproduce** with Python 3 by running the file replay.py in this directory. It checks the algebraic balance identity, the terminal-ancestry identity for every reachable label, equivalence of both weak budgets with exact unitary perfection, and the quantitative collision bound on every generated row. A successful execution ends with BUDGET_COLLISION_PSEUDOFORESTS_PASS.
