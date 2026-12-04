# Simultaneous exact balances at both ends of the prime support

We give five finite integers with \(\max_p v_p(n)=v_2(n)=729\), complete closure under every \(p^{v_p(n)}+1\), exact dyadic balance, and exact incoming multiplicity at **every** \(q>Q_{729}\) for \(\kappa=1/208\), so that \(\lfloor Q_{729}\rfloor=1483\). In addition, each matches every prime up to the indicated cutoff \(s\). All five have abundance strictly below two. These are different integers from the [dyadic-only shell witness and original mesh](MEASUREMENTS.md).

| All primes \(\le s\) also matched | Anchors | Support size | Primes \(>1483\) | Large repeated primes | \(2-\sigma^*(n)/n\), rounded | First mismatched prime \(r\), \(t_r,B_r\) |
|---:|---:|---:|---:|---:|---:|---|
|5|341|378|143|1|\(8.289672817414\cdot10^{-6}\)|\(7,4,83\)|
|11|363|398|163|1|\(3.790612373349\cdot10^{-6}\)|\(13,3,48\)|
|17|432|474|239|2|\(2.654947296788\cdot10^{-6}\)|\(19,1,43\)|
|23|411|451|216|2|\(0.098537860856\)|\(29,1,17\)|
|31|421|464|229|2|\(0.479454214493\)|\(37,2,23\)|

For instance the \(s=17\) case includes the large rows \(2^{729},3^{243},5^{92},7^{81},11^{36},13^{48},17^{30}\). All their successors fit inside the support and the exponents at all of these bases match exactly once the extra 2 is included. This numerical example shows that simultaneous small-prime and large-prime checks do not already exclude \(a=729\). A single value of \(a\) cannot settle asymptotic impossibility. The gaps shown are achieved values, with no assertion that any are optimal, or that a gap grows with the number of exact primes.

## Additivity of changes on disjoint sets of input rows

For an integer \(n=\prod p^{t_p}\), allow \(t_p=0\) and put \(s_p(0)=1,\ s_p(t)=p^t+1\) for \(t\ge1\). The valuation discrepancy at \(q\) is \(D_q=\sum_p v_q(s_p(t_p))-t_q-\mathbf1_{q=2}\). A change on a finite set \(I\) of input rows to exponents \(t'_p\) adds exactly
\[
 \delta_q(I)=\sum_{p\in I}\big[v_q(s_p(t'_p))-v_q(s_p(t_p))\big]
                 -\mathbf1_{q\in I}(t'_q-t_q).
\]
For pairwise disjoint sets \(I\) the discrepancy increments sum for **every** \(q\), even if the output rows share targets. Their abundance multipliers also multiply, by the unitary Euler product. Thus alternatives which are individually neutral at all large primes can be selected using only linear constraints on the remaining valuation increments and a scalar constraint on the log abundance. This finite search reduction does not prove that an asymptotic supply of suitable row changes exists.

## Construction and exact verification

Start with all primes \(p\le1483\); for odd \(p\) initially take the largest exponent satisfying \(p^{t_p}<2966\). Replace the exponents at the fixed small primes by the values in the certificate. Adjoin and update exponents at \(q>1483\) using their full incoming valuations. For the search, candidate changes of low exponents to 1, 2 or 3 were paired with the complete correction at the newly induced large-prime output tree. Mutually exclusive alterations of the same input row were prohibited. Sets of changes were selected by integer linear programming with exact desired small-prime increments and a numerical bound on log abundance. All completed candidates were then checked anew, including an independent computation of the giant shell via integer gcd. No optimization software or floating-point search is required to replay any witness.

The [certificate](boundary_shell_certificates.json) contains the fixed small exponents, all changes at the lower primes, supplementary full factorizations and recursive prime certificates. For each witness the [Python verifier](verify_boundary_shells.py) starts over with no high exponents, reconstructs its actual high support in nine updates, computes \(n,\sigma^*(n)\) as integers, and checks every assigned exponent. With \(g=\gcd(2n,\sigma^*(n))\) it additionally strips all primes at most 1483 from each of \(2n/g,\sigma^*(n)/g\); both quotients then equal one. Each designated small prime is also absent in both reduced integers. Thus this gain in exactness is verified independently of the matching model. [Exact replay](BOUNDARY_SHELLS_LOG.txt).

[Lean 4.33.1 finite arithmetic certificate](BoundaryShell.lean) for the third case lists the actual 474 primary rows. The kernel checks the cross-product of source and target after removing middle-prime factors, the strict gap in (2654947,2654948) times 10^-12, and equivalence of divisibility by every prime power at the two requested ends. The proof only concerns the listed row products; primality of their base labels is checked separately by the Python certificates. [Kernel replay](BOUNDARY_SHELL_KERNEL.txt).
