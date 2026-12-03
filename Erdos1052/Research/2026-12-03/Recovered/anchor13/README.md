# Erdős 1052 — forced root 13, global all-tail cap, and closed exponent branches

2026-12-03. **The original H2 absolute bound is still open.** This run excludes complete infinite parity classes, not just a larger finite set of exponent congruences. No upper limit on transfer X, total mixed vertices, number of leaves, height, or large labels is imposed. The finite computation certifies an analytic upper bound on *all* high labels. It is not a finite scan of a or e. M = mathematical argument; C = executed exact computation; P = uncompiled Lean candidate; O = open.

## 0. Target and inherited normalization

Unchanged problem: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Historical parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8; historical target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40. The saved manual reconstruction `target_from_log.txt` is copied, not authenticated against actual parent source. Historical mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 (reported v4.33.1). No upstream retrieval or GitHub operation.

As in prior K05/K06, consider positive a,e and a finite set P of distinct primes not 2,5, satisfying

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P} p.   (E)

This is the exact balance from unitary perfect n under the support assumption. Odd n is impossible: each odd prime power contributes an even factor to the unitary divisor sum, but v2(2n)=1, forcing only one odd prime power, whose unitary sum cannot be twice itself. Define F(S)=prod_{p in S}(p+1)/p. Each ordinary prime has exactly one supplier among the two sources and the ordinary p+1 factors, counted with multiplicity. Children are strictly smaller than ordinary parents. Therefore there are disjoint complete source forests D2,D5, with h_p=v2(p+1)>=1, t_p=v5(p+1)>=0 and p+1=2^h_p 5^t_p prod children. Define c=v5(2^a+1), X=c+sum_D2 t_p, Y=sum_D5 h_p. Then

    F(P)=2/[(1+2^-a)(1+5^-e)], H2+Y=a,
    F(D2)=5^X/[2^Y(1+2^-a)], F(D5)=2^(Y+1)/[5^X(1+5^-e)],
    X>=1, Y=floor(log2(5^X)), e=X+sum_D5 t_p.

Here H2 denotes sum_D2 h_p (not the name of the problem). These follow by cancellation and the 2/5-adic balances since v2(5^e+1)=1. In particular a>=2. Only e>=41 and (for one specific corollary) the original exclusions v2(a) not in {2,3,4,5,6,7} are used. The latter follow from the exact parent modulus conditions in the recovered display. Other results below require only (E) and e>=41.

## 1. M — a uniform bound over unrestricted high primes

Assume 13 is a source root in either forest. Its only ordinary child is 7, which is a leaf; the fixed component has F=16/13. It cannot supply or be supplied by any other ordinary vertices. Suppose first that 3 occurs in P. It is a leaf. If a or e is odd, the corresponding source supplies 3; otherwise its unique supplier is an ordinary prime r congruent to 2 modulo 3. Because v3 of (E) on the right is 1, no other ordinary p can have 3|p+1. If 3 is absent, all p in P are congruent to 1 modulo 3. Consequently the only possible ordinary prime congruent to 2 modulo 3 is r, when it exists.

At every internal ordinary vertex select its smallest child. The selected edges partition the whole ordinary forest into disjoint increasing paths, each starting at a genuine leaf. Indeed each ordinary vertex has at most one parent and at most one selected child, and following selected children down terminates at a leaf. The path from 7 is exactly 7,13. The path from 3, if it exists and 3 has an ordinary supplier r, contains r immediately because 3 is its smallest child. All vertices on every other path are congruent to 1 modulo 3 and are different from 7,13. Their initial labels are smooth leaves of the form 2^h5^t-1, h>=1,t>=0.

For any increasing path p0,...,pn, its steps satisfy p_{j+1}>=2p_j-1. Thus p_j>=1+2^j(p0-1). Comparing each factor with this lower bound and telescoping gives

    prod_{j=0}^n (1+1/p_j) <= 2^(n+1)(1+(p0-1)/2)/(1+2^n(p0-1)) < U(p0),
    U(p)=(p+1)/(p-1).

This also follows by induction from F({p}) U(q)<=U(p) when q>=2p-1. It includes every path length and every number of branching vertices. In particular, the path starting at 3 has factor at most 4/3 if 3 is a source root, (4/3)*(1+1/r) if r is a source root, and (4/3)*U(r) otherwise. The path is absent if 3 is absent.

Set B=16384. For an allowed prime p<B (p=1 mod3, p!=7,13), define

    L(p)=min(B,2p(p+2)-1),
    E(p)=(p+1)/p * max( U(L(p)), { E(q): p<q<L(p), q allowed prime,
                                             q+1=2^h5^t p, h>=1,t>=0 } ).

The recursion strictly increases labels, so it terminates. If the next selected parent is branching, its other child is at least p+2, so its label is at least 2p(p+2)-1. If the next label is at least L(p), its entire remaining path is bounded by U(L(p)). Otherwise it must be unary, and the exact finite recurrence includes it. Termination at p is also covered since U(L)>1. This proves by descending induction that E(p) bounds the whole path, irrespective of its length, other paths, and labels above B. The set of possible low leaves is determined by the smooth form and the mod-3 condition. Every distinct leaf occurs at most once. It is legitimate to multiply the E bounds for *all* allowed low leaves even if some cannot occur together: this is an overestimate, with each factor >1.

For high leaves, write G=sum_{h>=1,t>=0,2^h5^t>B+1} 1/(2^h5^t). Each high leaf's path is bounded by U(p)=1/(1-2/(p+1)). Since prod(1-x_i)>=1-sum x_i for finite x_i in [0,1], the combined high-leaf factor is at most 1/(1-2G) whenever 2G<1. This sums over ALL smooth pairs, including composite candidates and arbitrarily large charges. The high portions of low-leaf paths are already included in E; no omitted tail and no bound on number of actual high leaves. Compute G exactly by summing the geometric tail in h for each t with 2*5^t<=B+1 and summing all remaining t geometrically. Independently sum in the opposite order. Both give 28637/51200000.

Let C=(64/39)*prod_{allowed low leaves p}E(p)/(1-2G), where 64/39=(4/3)*(16/13). The two independent exact implementations give C=1.986229032303785... <1987/1000. See `independent.json` for the exact numerator/denominator and the 13 low leaf labels/caps. For T(A)=2/[(1+2^-A)(1+5^-41)], both implementations verify

    C < T(8),       (3/4)C < T(2),
    C U(665) < T(8),
    C*(333/332) < T(8).

As U decreases, these imply the following full-range theorem (assuming e>=41 and 13 is a source root):

    (i) 3 must occur in P, because a>=2 and otherwise F(P)<T(2).
    (ii) If 3 is a source root, a<=7.
    (iii) If a>=8 and r is the ordinary supplier of 3, then r<=664.
    (iv) If a>=8 and that supplier r is itself a source root, then r<=331.

The two integer cutoffs are the first integers satisfying the respective strict inequalities for this particular certificate; no optimality for actual forests is claimed. The proof uses the existing smallest-child path method (previous pure_half_gap report) with the NEW forced 13 + unique 3-supplier mod-3 restriction, rather than a restriction on mixed charge. B is a proof cutoff, not a search bound for solutions.

## 2. M/C — closure of genuine infinite H2 branches

### e=2 mod4, odd a: impossible (no parent congruence exclusions needed)

Because e/2 is odd, 5^2+1=26 divides 5^e+1. Hence 13 is a source root of D5 and 7 is its child. Odd a forces 3 as a source root of D2. Section 1 gives a<=7. Since h_3=2 and the component 13,7 has h-sum 1+3=4, a=sum_P h_p>=6. Thus a=7. But 2^7+1=3*43, 43+1=4*11, and 11+1=4*3: prime 3 would have two suppliers. All indicated labels are distinct ordinary primes. Contradiction. (Alternatively the recovered parent excludes a=7 mod14.)

### e=2 mod4, 4|a: impossible under the original parent congruence conditions

The parent excludes k=v2(a) equal to 2 through 7; hence k>=8 in this branch. Since 4|a, c=0 and 2^a+1 is 2 modulo 3. It is entirely a product of ordinary source roots. Some such root r is 2 modulo 3 and hence supplies 3. By unique ordinary supply it is the only such root. The order of 2 modulo r divides 2a and does not divide a, so its dyadic valuation is k+1. Thus 2^(k+1)|r-1 and r>=513. As a>=8, Section 1(iv) forces r<=331, contradiction. This removes the entire high-dyadic class, including arbitrarily large odd parts, without relying on a scan of Fermat factors.

### Consequences for the surviving e=2 mod4 class

We have proved a=2u with u odd. If 3|u, then 2^6+1=65 divides 2^a+1, so 13 is supplied by both sources, impossible. If 5|u, then 2^10+1=1025=25*41 divides 2^a+1. Ordinary 41 supplies 7 via 42, which is already supplied by 13; impossible. Thus gcd(u,15)=1. The order of 2 modulo 25 is 20 (2^10=-1 mod25, the proper divisors of 20 do not give 1), so 25 cannot divide 2^a+1; c=1. The ordinary root product of D2 is (2^a+1)/5=1 mod3, while that of D5 is (5^e+1)/2=1 mod3. By uniqueness there is exactly one ordinary prime r=2 mod3 supplying 3, and neither source can contain r as a root (the root products would then be 2 mod3). So r is an internal vertex, meaning it has an ordinary parent. Since a>=4 (forced 13,7) and a=2u with gcd(u,15)=1, the possibility a=6 is excluded and a>=8. Section 1(iii) gives r<=664, independent of a,e,X. This internal-anchor bound is not a bound on its ordinary parent or on the rest of either forest.

### e odd, 6|a: impossible (no parent congruence exclusions needed)

Odd e forces 3 as a source root of D5. It forces a even since otherwise 3 would be supplied twice. If 4|a, the binary source root product is 2 modulo 3 with c=0, again forcing a second supplier of 3; so a=2u with u odd. When 6|a, a/6 is odd and 65|2^a+1. Hence 13 is a D2 source root. Section 1(ii) gives a<=7, so a=6. Then D2 consists exactly of 13,7 and c=1, X=1. The equation gives Y=2. D5 already contains 3 with h_3=2, and all ordinary vertices have h>=1, so D5={3}. It follows e=X+t_3=1, contradicting e>=41. In particular no actual H2 solution with odd e can have 3|a.

## 3. C — execution and independence

`audit.py`: exact Fraction, trial division, forward smooth multiplier enumeration, geometric sum in h first. `verify.py`: Eratosthenes sieve, reverse factorization of all allowed q+1, descending recurrence, geometric sum in t first, integer cross multiplication. Both programs executed via RUN.sh; their complete JSON outputs agree byte-for-byte. Each finite low-leaf cap and the high-tail sum are given in the output. All threshold comparisons, including minimal integer cutoffs, succeeded. No exponent search, no assertion of an H2 solution. Three previous ZIP manifests were checked; actual counts in prior_integrity.txt. Novelty relative to accessible records only; no current remote comparison. Source references: prior `erdos1052_pure_half_gap_20261203.zip` (path envelope/leaf sum), `erdos1052_run_compression_20261203.zip` (normalization), `erdos1052_nested_divisibility_20261203.zip` (target display); Graham 1989, *Unitary Perfect Numbers with Squarefree Odd Part*, historical path-method reference. No new external theorem is needed.

## 4. P/O — formal and mathematical residuals

Anchor13Arithmetic.lean contains six uncompiled arithmetic candidates, with axiom-report commands. The graph-to-balance bridge, path partition and finite recursive certificate have not yet been encoded in Lean. No new postulated facts, placeholders, official H2 declaration or claimed checker success. Lean/Lake/Elan and the authenticated parent/checker are not installed/mounted here; see environment.log. New kernel acceptance zero. `UCRT64.md` describes offline reproduction. These results cannot yet be submitted as the official one-file H2 proof.

Bounded X: the closed parity classes exclude all divergent sequences in those branches, without even using the bound on X. The residual e odd, a=2u with 3 not dividing u; e=2 mod4, a=2u with gcd(u,15)=1 and a bounded internal 3-supplier; e=4 mod8 and general a remain open. Unbounded X: the same exclusions and the same fixed small internal-anchor result hold, with no control of its ancestors or transfer budget. The overall uniform a bound is NOT established. The high-dyadic e=4 mod8 branch in particular is not closed by replacing 13 with 313: the analogous relaxed cap need not be below 2, so no claim of extension is made. Next main obligation: exploit the bounded internal 3-supplier in e=2 mod4 using the two complete source equations, not just enumerate more possible prime labels; simultaneously handle e=4 mod8 and odd e. No quantitative completion increase or claim of a proof of the Erdős conjecture. Assignment, problem, lease and frequency unchanged, no GitHub work, no official submission.
