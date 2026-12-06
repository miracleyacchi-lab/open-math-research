# Transition-local binary run rigidity (2026-12-07 JST)
M: conditional paper proof. C: exact finite regressions. P: Lean arithmetic helpers only. O: H2 OPEN.
Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, exact declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985. Start ledger 3b4d37c0e312561d0ac3c9b1b2e880a40f0fc930, pointer 2af18641bc79b67323f67bc34727402349b5560e, verification bcec3ec0a1c0ed584594f683baf2ca583a594cfb, workflow 31654a76c02d8d9d5108cc31f32268eb530e61c2. Reviewed weighted-monomial, nested-ray-monomial, nested-packet-gap, odd-quotient-packing, ledger M15/M17 global digit complexity and unit-signature bounded-edit counting. No exhaustive archive reproof or worldwide priority claim.

## Scope
Actual binary source forests D strictly contained in D' at equal X, a<a'. The difference is r>=2 disjoint nonempty pure unary paths extending old distinct roots p_i to new roots p_i'. Other roots and direct five factor are unchanged with fixed odd product C>1. Each step p_(i,j)=2^h_(i,j)p_(i,j-1)-1, h>=1. H_i=sum h, M=min H_i, D_i=sum_j 2^(sum_(k>j) h_(i,k)) odd; p_i'=2^H_i p_i-D_i. C prod p_i=2^a+1, C prod p_i'=2^a'+1, a'=a+sum H_i (same X => same Y). No cap on path lengths.

## Exact growth and congruence
F(D')/F(D)=(1+2^-a)/(1+2^-a')<1+2^-a, so every new prime exceeds 2^a. Thus 2^H_i p_i>=2^h_(i,1)p_i>2^a+1 and C prod p_i/max p_i<2^M. Reduce new source equation modulo 2^M to get C prod D_i == (-1)^r mod 2^M.

## Binary inverse runs
For odd C>1, epsilon=+-1, 0<=x<2^M and Cx==epsilon mod 2^M, every constant-bit run in the full M-bit word has length <=B=floor(log2(C+1)). x is odd; x_k=x mod 2^k, t_k=(C x_k-epsilon)/2^k is integer with 1<=t_k<=C-1 for k>=1. A zero run of length l starting at k>=1 gives t_k=2^l t_(k+l); a one run gives C-t_k=2^l(C-t_(k+l)). Both give 2^l<=C-1. Initial run is ones, so 2^l divides C+epsilon, positive <=C+1. Final truncated run obeys same proof.

## Signed run count
Adding or subtracting 2^j modulo 2^M flips consecutive bits through the carry/borrow terminating bit, or through the top bit on overflow. Adjacent equal/unequal status changes only at exterior edges, at most two. Therefore a signed sum of L powers of 2 has <=2L changes, hence <=2L+1 runs. For b_i the number of one-runs of D_i mod 2^M, each run is difference of two powers. Their product modulo 2^M has a signed expansion of length <=L=2^r prod b_i. Combining:
M <= B(2^(r+1) prod b_i+1),
C prod p_i/max p_i < 2^[B(2^(r+1) prod b_i+1)].
Full D_i has exactly 1+#{j>=2:h_(i,j)>1} one-runs; truncation cannot increase it. Only terminal M binary-charge positions need be considered.

## Consequence and limitations
In prior conditional nested fixed-X pure-ray normal form, select successive configurations where all growing endpoints move. If r,C fixed, all p_i->infinity, then for every K only finitely many such transitions can have all b_i<=K. Quantitatively min p_i<2^[B(2^(r+1)K^r+1)/(r-1)]. Thus max b_i->infinity, even allowing arbitrary long pure doubling blocks and unbounded earlier history. This is transition-local, stronger than merely requiring global complexity to escape. Fixed dyadic layer b=2^v2(a) gives C>=2^b+1: every factor of that fixed divisor remains a source factor by uniqueness of supply; direct five factor is unchanged in the stated scope. C=1 cannot be discarded from the arithmetic lemma: (2^M-1)^2==1 mod 2^M for arbitrary M, one run per factor; not an actual H2 example.
Does not establish simultaneous growth in original consecutive pairs, nor bound incremental complexity, r, C, or general X. Asynchronous pairs may combine arbitrarily many transitions. General incomparable bounded-X, unbounded-leaf bounded-X and unbounded-X remain open. No a bound, no percentage increment. Full manuscript and primary audit retained locally. Elementary proof; no external theorem needed. Public problem status https://www.erdosproblems.com/1052.
