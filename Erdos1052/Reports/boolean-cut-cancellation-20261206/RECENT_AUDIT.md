# Independent audit of recent Erdős 1052 work

Date: 2026-12-06 JST. Auditor: recent_audit subagent. Repository snapshot: `c0849779b58cad018e05b81061345c8d1baaaefb`.

## Scope

Reviewed the headings and principal mathematical/status statements in ledger lines 1701–3397. Four related proof originals were read in full: `dual-residual-ratios-20261206/PROOF.md`, `frontier-residual-rank-20261206/PROOF.md`, `internal-cofactor-intervals-20261206/PROOF.md`, and `cut-residual-order-20261206/PROOF.md`. This is not a reproof of every linked historical manuscript, a replay of every certificate, or a fresh Lean verification. The mathematical content of the latest elementary dual-residual argument was checked directly; its published analytic inputs were not independently reproved here.

The original dual-residual audit script (Git blob `4514ec5cdcbb09930e4bb49b62d9710421357b87`) was fetched, inspected, and rerun locally. It passed, reproducing 6045 ratio identities, 6040 adjacent dual coprimalities, 15571 frontier pair gcd checks, 7791 frontier product budgets, 5829 small-ratio counts, 2769 leaf-mass checks, and 152 cross-source cancellation checks. The fixtures include 8 locally admitted sources, 252 relaxed forest profiles, and 3 known exact E controls outside H2. These are finite arithmetic regressions, not examples satisfying the unresolved H2 premises or a proof by testing.

## Conclusions about prior work

The recent program proves many valid necessary conditions on any large solution: growing packet charge, distributed rather than bounded-site charge, large residual complexity, low-residual cut concentration, and restrictions on shared cores. It does not yet supply an absolute upper bound on a, e, or X. Neither bounded-X incomparable supports nor unrestricted growing X is excluded.

Several tempting missing premises are explicitly *not* established: a large source need not have a near-tight cut, a useful common core, a bounded number of leaves, a bounded-width forest, a small reduced residual ratio, or a uniformly good polynomial/compression representation. The new p-adic estimate bounds remaining own charge in terms of reduced-ratio height; it cannot be reversed into an upper bound on that height without additional mathematics. The recorded relaxed counterexamples explain why budgets, finite congruence screens, or shape-only estimates cannot establish these missing premises by themselves.

Latest elementary identities checked: for an ancestor cut A and complete complement I, with V=beta^h gamma^w, root product R, terminal residual t=gamma^k-beta^d, u=gamma^(k-w)R-beta^(d+h), delta=V-R,

    u + gamma^(k-w) delta = beta^h t.

Consequently g=gcd(u,delta) divides t, g is coprime to surviving ordinary roots, and adjacent cuts have coprime g. The stated two-source terminal residuals are coprime. The published adjacent and frontier reduced-height inequalities follow with the displayed constants. No error was found in these checked elementary assertions.

## Independent proof of the proposed cube cancellation theorem

Let r>=2 freely available frontier vertices be p_1,...,p_r and let N=2^r. Index cuts by subsets J of [r]. Each g_J divides the same positive integer t and g_J is coprime to g_(J triangle {i}). If a pair of cuts differs by disjoint changed sets U,V, then its abundance ratio is F(U)/F(V). Write this ratio as A/B in lowest terms and put Delta(U,V)=|A-B|>0. The positivity follows from the largest ordinary prime in the symmetric difference. The general cut-gcd identity gives

    gcd(g_J,g_K) | Delta(J minus K,K minus J).

For an integer radius s with 1<=s<=r, let D_s be the lcm of these nonzero Delta over changed sets with 1<=|U|+|V|<=min(2s,r). Put c_s=gcd(t,D_s), B_s=sum_(j=0..s) binom(r,j), and q_s=floor(N/B_s). Then

    product_J g_J | t^q_s c_s^(N/2-q_s).

Proof: for each prime ell and positive level k, let C_k be the subsets J with ell^k|g_J. A fixed-coordinate matching gives |C_k|<=N/2. If k>v_ell(D_s), any two members have Hamming distance at least 2s+1; their radius-s balls in the r-cube are disjoint, so |C_k|<=q_s. Summing the cardinalities over k<=v_ell(t) gives q_s v_ell(t)+(N/2-q_s)min(v_ell(t),v_ell(D_s)), exactly the valuation of the claimed right side. This proves integer divisibility, not just a size estimate. No small-D_s or small-residual assumption is used.

If V_J=V/product_(i in J)m_i and M=product_i m_i, the existing pointwise inequality L_J>=t V_J/(2 gamma^k g_J) and product_J V_J=V^N/M^(N/2) imply

    (product_J L_J)^(1/N)
      >= t^(1-q_s/N) V /
         [2 gamma^k sqrt(M) c_s^(1/2-q_s/N)].

## Diamond improvement and spread-only control

For i!=j, same-sign opposite corners have gcd dividing p_i+p_j+1; exchanged corners have gcd dividing |p_i-p_j|. Let E_ij=lcm(|p_i-p_j|,p_i+p_j+1). Partition the cube into its N/4 faces in directions i,j. Level counting on each face proves

    product_J g_J | [t gcd(t,E_ij)]^(N/4).

Taking the gcd of these bounds over all pairs proves

    product_J g_J | [t c_*]^(N/4),
    c_*=gcd(t,gcd_(i<j) E_ij).

This can be strictly stronger than multiplying adjacent coprimality bounds. For r=2 or 3 it dominates the radius-one lcm bound; at larger r the comparison depends on the actual exceptional factors. Taking the smaller of both valid numerical bounds is permitted.

For r>=3, the common exception has a further unconditional restriction depending only on frontier differences. Set z_i=(p_i-1)/2. Since t is odd and E_ij divides |p_i(p_i+1)-p_j(p_j+1)|, the elementary second-difference identity for f(x)=x(x+1) gives, for every distinct i,j,k,

    c_* | (z_i-z_j)(z_i-z_k)(z_j-z_k).

Indeed the corresponding identity in p-coordinates is

    (p_i-p_k)(f(p_i)-f(p_j))
    - (p_i-p_j)(f(p_i)-f(p_k))
    = (p_i-p_j)(p_i-p_k)(p_j-p_k),

and the power of 2 can be removed because gcd(t,2)=1. Thus c_* divides the gcd of all such triple products. In particular c_*<=W^3/4 for W=max z_i-min z_i, using any three ordered z-values and uv(u+v)<=W^3/4. This removes dependence on the absolute frontier location in this exception bound; it does not bound the actual width W.

## Novelty and remaining limitation

The inspected ledger and latest original proofs contain arbitrary-pair gcds, adjacent coprimality, singleton-frontier factorial repetition, and height/rank packing, but no Hamming-ball bound on cancellation across all Boolean cuts was found. A keyword search for Hamming, sphere packing, Boolean cancellation, and diamond produced no corresponding earlier result. This supports recording the application as a new repository lemma; it is not a claim of literature-wide originality. Hamming sphere packing itself is an elementary standard counting argument, supplied explicitly above.

The theorem applies uniformly to arbitrary r and exact-source exponents. Its conclusion is a constraint on simultaneous cancellation and a lower bound on reduced heights. The actual c_s, frontier spread, and reduced heights remain uncontrolled from above. Therefore it does not prove a uniform exponent bound or settle H2/#1052. A future proof must derive a conflicting upper estimate from genuine source factorization and primality, or a different universal contradiction.

## Independent implementation of the combinatorial capacity

`independent_packing_check.py` was independently written using only Python standard-library modules and does not import the source/forest audit. The executed result is `independent_packing_check.json`, status PASS, Python 3.12.16, source SHA256 `e9e9bcf300c476542357a57f593f5cd7ca32d1b0cb59a51665320b1ccfb1e3e7`.

- Exhaustively inspected all 65,812 subsets of Boolean cubes of dimensions 1–4, including empty and singleton sets.
- Performed 262,948 radius/subset checks, using direct pairwise Hamming distances; verified the independent-set and radius-s sphere capacities.
- Checked 80,448 integer divisibility cases over all nested supports for a prime and its square, with denominator thresholds 0, 1, or 2.
- Checked 9,600 deterministic abstract arrays of divisors of `3^3 * 7^2 * 11^4`, allowing threshold valuations below, equal to, and above each terminal valuation. Recovered the prime-power supports from the constructed integer factors, independently checked nesting, adjacency coprimality, high-level distances, and final product divisibility.

The exhaustive maximum sizes of adjacency-free sets for dimensions 1–4 were 1, 2, 4, and 8. The maximum distance-at-least-three code sizes were 1, 1, 2, and 2; in dimension 4 the elementary sphere bound is 3 and is therefore valid but not sharp. These checks verify the finite combinatorial implementation, not the existence of actual large source forests or the unresolved exponent bound.
