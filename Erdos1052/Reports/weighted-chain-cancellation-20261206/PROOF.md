# Weighted-chain cancellation on arbitrary disjoint forest blocks (2026-12-06 JST)

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Necessary conditions, paper proof, not an H2 solution or literature-priority claim.

## Setting

Assume exact E: (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod P, distinct ordinary primes P outside {2,5}, positive exponents. Ordinary prime supply is unique; children smaller than parent, so two disjoint complete forests. For beta=2 or5, gamma=7-beta, n=a or e, Q=beta^n+1 and source D, write H(A), W(A) for own and cross valuations, F(A)=prod_{p in A}(p+1)/p. Under H2 the source valuation identities give d=n-H(D)>=1, k=v_gamma(Q)+W(D), t=gamma^k-beta^d>0, F(D)<2. For an ancestor cut A, remaining I, h=H(I),w=W(I),root product R, put V=beta^h gamma^w, Delta=V-R, M=gamma^(k-w)R,v=d+h,u=M-beta^v>0. Exact cancellation gives beta^H(A) M=Q F(A), gcd(u,beta)=1, u+gamma^(k-w)Delta=beta^h t. Thus g(A)=gcd(u,Delta)|t, including Delta=0 on the full cut. If t=1 all g are 1.

Fix A0 and r>=1 nonempty pairwise disjoint additions B_i with A0 union B_i ancestor-closed. These may have arbitrary depth, branching and multiple roots. For S subset [r], A(S)=A0 union union_{i in S} B_i and g_S=g(A(S)). Reduced F(B_i)=s_i/t_i, where t_i is the product of consumed initial remaining roots by unique supply; t_i>1 and pairwise coprime. T=prod t_i divides R(A0)<=Q. For t>1 choose an integer L>=1 with T<=t^L.

## Weighted separation and simultaneous cancellation

For S proper subset S', m=gcd(g_S,g_S') is coprime to beta; both M(A(S)),M(A(S')) are units modulo m and congruent to beta^(n-H(A)) there. Therefore F(A(S'))/F(A(S)) is 1 modulo m. Its reduced numerator-minus-denominator is divisible by m. This ratio lies strictly between 1 and 2 since it equals the product of the nonempty disjoint block factors in S' minus S and F(D)<2. Its reduced denominator divides the product of the corresponding t_i. Hence

(1) gcd(g_S,g_S') < prod_{i in S' minus S} t_i.

No need for t_i coprime to t: only the two M's are inverted modulo their common gcd.

For any finite list of divisors g_i of t,

(2) prod_i g_i | t prod_{i<j} gcd(g_i,g_j).

At each prime-power level multiplicity z satisfies z<=1+binom(z,2); sum levels. Equivalently compare all valuations with their maximum.

Fix integer h0>=1 and call S high if g_S^h0>=t. For 2h0 high sets in a strictly increasing chain S_1,...,S_(2h0), product g_i>=t^2 and (2) forces product of pair gcds>=t. Define P_j=prod_{i in S_(j+1) minus S_j} t_i. Multiplication of (1) over pairs yields

(3) t <= prod pair gcd < prod_j P_j^[j(2h0-j)] <= (prod_j P_j)^(h0^2),

using (h0-j)^2>=0. This improves the exponent from the number of pairs to the maximal edge-crossing count h0^2, and handles mixtures of small primes rather than a single large common prime power.

If N_high>=1 high sets lie on a chain, take J=floor((N_high-1)/(2h0-1)) complete windows of 2h0 successive high sets, sharing just the endpoint between windows. Their charged block increments are disjoint. For J>=1, (3) gives t^J<T^(h0^2)<=t^(L h0^2), so J<L h0^2; for J=0 likewise. Including the empty-high case:

(4) N_high <= K=(2h0-1) h0^2 L.

In particular h0=1 gives L and h0=2 gives 12L. No smoothness, width or residual cap.

## Count all cuts and geometric-mean upper bound

A uniform permutation gives a maximal chain; each size-j subset is on it with probability 1/binom(r,j). By expectation and (4),

sum_{S high} 1/binom(r,|S|) <= K.

Filling ranks in decreasing order of their capacities shows that the total high count is at most the sum of the min(K,r+1) largest binomial coefficients binom(r,j). The fraction is <=min(1,K binom(r,floor(r/2))/2^r)<=min(1,K/sqrt(r+1)). The central-binomial inequality follows by induction: even-r probabilities from 2k to 2k+2 multiply by (2k+1)/(2k+2), whose square is <=(2k+1)/(2k+3); the odd-r step uses the same factor. Therefore if fraction eta>0 is high,

(5) r+1 <= (K/eta)^2.

If t>=Q^delta, L<=ceil(1/delta); no bound on prime factors of t is necessary. More generally T<=t^L suffices.

Let Z=log(g_S)/log(t) for uniform S, 0<=Z<=1. For 0<alpha<=1 choose h0=ceil(1/alpha)<=2/alpha. Then {Z>=alpha} is contained in the high family, so Pr(Z>=alpha)<=min(1,B/alpha^3), B=16L/sqrt(r+1). For B<1 integrate the tail on [0,1] split at B^(1/3): E Z<=B^(1/3)+(B/2)(B^(-2/3)-1)<=1.5 B^(1/3). For B>=1 use E Z<=1. Consequently

(6) (prod_S g_S)^(1/2^r) <= t^min(1,(3/2)*(16L/sqrt(r+1))^(1/3)).

When L=o(sqrt(r)), mean log cancellation is o(log t), even for arbitrarily smooth t and varying blocks. No assertion that every H2 solution has such width or transfer scale. At bounded X both t2=5^X-2^Y and t5=2^(Y+1)-5^X are bounded, so this theorem does not bound a when T grows. At unbounded X, neither L=o(sqrt(r)) nor large r is automatic. Small cancellation does not bound raw/reduced heights. Both divergent regimes and original H2 remain open; no progress-percentage change.

Prior: Boolean cut cancellation, private-coordinate packing, linear cancellation mass; pairwise gcd premise reused, not counted as new. The new chain budget controls high gcds composed of different small primes, whereas the previous high-density large-prime-power analysis controlled fixed levels. Reference problem https://www.erdosproblems.com/1052 ; Graham 1989 and Subbarao-Warren 1966 only historical context. The counting argument is self-contained.

## Executed checks and limitations

Primary Python/SymPy local-source and relaxed rational cubes: 8 admitted local sources, 402 arbitrary-block cubes, 67 full-component cubes, 67 singleton cubes; 2256 comparable-pair checks in these local cubes; 180 synthetic cubes, 594938 comparable-pair checks, exact LYM and max-chain checks at h0=1..5. Independent standard-library checker: 26214 valuation lists, 10200 edge crossings, 404372 pair gaps, 24000 chain caps, 110991 high windows (98886 h0>1), 65812 Boolean families. Both scripts executed twice, byte-identical results; counts overlap. Synthetic data not H2 witnesses; independent checker covers combinatorial arithmetic, not actual forest enumeration. Local full proof, scripts, outputs and hashes retained. Primary output local Git blob 8d29ab48b640f399daad6903da6b9c09c5b19f69; independent output 82be02018e5b4326445baa597c04e2eaf3641d3c. Local full proof 5134791b4d869b1a070cca4a41a3a79d0d2abe8f; primary script 4b431bb163c26fcf22efdd823ffb11e35fb4afbe; independent script ffa1018ebc3100ce60699f496dbf3c6c75185dee. This is a condensed proof, not a claim exact local full-proof blob uploaded.

Lean/Lake not present locally. Only arithmetic helper candidate (list valuation budget and crossing inequality), full theorem not formalized. Prior private-coordinate CI run 47649884032 was cancelled at build/kernel/axiom step. No official checker, submission, lease or role changes.

## Cheap subcube corollary (additional result)

For any nonempty J subset [r], m=|J|, T_J=prod_{i in J}t_i and L_J>=1 with T_J<=t^L_J, set K_J=(2h0-1)h0^2 L_J. Fix all choices outside J. Each fiber is a valid m-dimensional Boolean cube and (1)-(4) hold with the same t and chosen weights, regardless of the outside choices. Summing the fiber counts gives total high count <=2^(r-m) C_m(K_J), hence the high-density and mean-log-cancellation bounds hold with r,L replaced by m,L_J for any selected group J. For each m choose the m smallest denominators. This can be effective even when T for the full cube is vastly larger than t. If a growing selected group has L_J=o(sqrt(m)), mean log cancellation on the entire cube is o(log t). No guarantee of such a group in every H2 solution.

Additional separate exact synthetic check fiber_check.py: 100 rational cubes with eight small and two very large denominators, 3000 fiber bounds, 306900 fibers (including empty high families), 900 strict improvements over the full-cube cardinality bound, all 100 h0=1 examples with a nonempty high family and nontrivial subcube bound while full-cube bound is trivial. Two runs byte-identical. Local script blob 06a6485c9d5c503517dca7932a665a0a8a1cbf1b, output 1b02a66cb348247c56cea262c40b95ea923f1753, updated full local proof cfd5a0494dcc589577bbc7d93feeb80103d017d9. Synthetic, not H2 witnesses.

Exact saved H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 retrieved through new-repository blob API; its Odd e -> e%6=1 is an implication, both parities retained. Prior CI cancelled, current activation 92713b404691fe90d0c549942a38782789595abf, run 47655059969 in progress at first check. No current kernel acceptance claimed.
