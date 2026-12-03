# Erdős 1052 H2: exact root-source audit (2026-11-30)

The official parent was reread from upstream main, blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`; PR #42923 is merged at `cc913ee9e59872de1983bc519cb412219c9a636f`. The public desk did not load and the older note fetch returned 429. No lease, note, submission, or release was performed. The exact goal remains a uniform upper bound on a. Results below are conditional on the earlier unformalized 33-prime mandatory core S of the odd-e/1951 branch and the established a=2 mod 4.

## Proof
For q in the ordinary support P, prime and different from 2,5, the balance forces exactly one source: one of 2^a+1, 5^e+1, or one p+1 (p in P). If a source prime is already owned by a successor of S, a root occurrence would give q^2 dividing the balance, contradicting FiveSupport.simple_prime. Since e is odd, all ordinary primes except 3 are 1 mod 3, and the source of 3 is the five-component. Downward closure is strict: an ordinary child q of p satisfies q <= (p+1)/2 < p. Thus, scanning the primes <= N in ascending order, every actual extra prime must pass the exact closure/ownership checks and the strict inequality product_{r in S union closure}(r+1)/r < 2. The script independently reconstructs the 138 extra candidates from the previous LP study. This is a necessary sieve, not a classification of actual solutions.

For an eligible root q, let o=ord_q(b), where b=2 or 5. If q|b^h+1 then o is even and h=(o/2)*t with t odd (cyclic subgroup of the nonzero residue field). Hence o mod 8=4 for b=2, h=a=2 mod 4; o mod 4=2 for b=5, h=e odd. Let d=o/2. Any prime r|b^d+1 must divide b^h+1. If r is already owned by S, or excluded by the necessary finite sieve, or has a forbidden successor, q cannot be a root. Orders are verified exactly by factoring q-1 and checking b^o=1 and b^(o/l)!=1 modulo q for every prime l|o. All primality checks are deterministic sieve or trial division.

## Results
N=5,000,000: 174,158 extra 1-mod-6 primes tested, 138 admissible; 13 initially unowned members of S plus these 138 yield 151 potential frontier primes. Of 302 root labels, 227 violate order layers, 55 collide with a core owner, 15 imply an inadmissible prime, 2 imply a large forbidden prime chain, and 3 remain unexcluded. Large certificates: 29642593 divides 2^88222+1, 17 divides 29642594; 53326733 divides 2^650326+1 and is 2 mod 3. Thus the roots 1587997 and 3901957 are forbidden for the two-component. All certificates are verified by modular exponentiation and exact primality, without computing huge powers.

Remaining ordinary root labels (q != 3,5 and q <= N):
- q=2499997, base 2, a=416666*t (t odd).
- q=255847, base 5, e=42641*t (t odd).
- q=2562943, base 5, e=427157*t (t odd).
Consequently if a<416666 and e<42641, no ordinary root except 3 lies below N. This is not a bound on either exponent.

The previous 17-extra-prime LP witness has 17 unowned frontier primes, none of which can be a root. If this exact finite prefix were realized by a genuine balance, each of its 17 frontier primes would require a supplier p>N in P with q|p+1. Suppliers need not be distinct: one large prime can supply multiple children. The prior LP majorant already allows large suppliers; this result does not eliminate the prefix or improve its abundance upper bound. It is a concrete new necessary constraint on unknown large primes, not an upper bound on a. No claim of proving H2 or its odd branch.

Reproduction: `python erdos1052_root_source_audit.py > erdos1052_root_source_result.json`. Python standard library only. The Lean candidate `Erdos1052RootSource.lean` uses the exact parent declarations for 3 generic source lemmas; no kernel execution available here, and the finite sieve and order computations are not Lean-verified. No new Lean acceptance claimed.
