# Arbitrary coprime successor rays (M), 2026-12-17 JST

Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its R2 children. Extends effective-local-marks-single-ray-20261217 (1fc5f520ca65758a60be046f30d096754cf32f01). No official node closed.

## 1. Irrational abundance without multiplier restrictions

Theorem. For any infinite pairwise coprime integers x_i>=2 satisfying x_i+1=k_i x_(i-1) (i>=1) with integer k_i>=2, the product F=prod_i(1+1/x_i) is irrational. In particular the k_i need not have bounded size or finite prime support.

Set M_0=1, M_i=prod_(j=1..i) k_j. The recurrence gives x_i-1>=2(x_(i-1)-1), so the product converges. Telescoping gives

    F_i=(x_0+1)M_i/x_i,
    x_i/M_i=x_0-sum_(j=1..i)1/M_j.

Put alpha=x_0-sum_(j>=1)1/M_j>0, t_i=x_i-alpha M_i=sum_(j>i)M_i/M_j. Then F=(x_0+1)/alpha, 0<t_i<=1 and t_i=k_i t_(i-1)-1. If F is rational write alpha=C/B in lowest terms. B t_i is a positive integer, hence k_i=(1+t_i)/t_(i-1)<=2B. The multiplier prime support is therefore finite.

Let S consist of the primes dividing infinitely many k_i. Eventually all k_i are S-smooth. Set D=B/prod_(q in S)q^v_q(B). For each q in S the valuation of M_i tends to infinity, so for all sufficiently large i, D alpha M_i is an integer divisible by every q in S. Since x_i are pairwise coprime, eventually they avoid all primes in the finite set S. Thus d_i=D t_i=D x_i-D alpha M_i is an integer with 1<=d_i<=D and coprime to all q in S. This includes D=1 and t_i=1.

Now D+d_i=k_i d_(i-1). Unique factorization forces k_i to be the full S-part of D+d_i and d_(i-1) to be its S-free part. Thus the later state uniquely determines the earlier state. A state v occurring infinitely often lies on a cycle of the deterministic backward map (by two occurrences). Every sufficiently late state is a backward iterate of a later occurrence of v, so all lie on the same cycle. The backward map is bijective on this cycle; the forward states and hence k_i are periodic. No forward determinism assumption is made.

One period of length T composes to x -> K x-c, with K a product of the k_i and gcd(K,x_j)=1 at a sufficiently late start j. The affine map is a permutation modulo x_j. Some positive iterate s returns 0 to 0, so x_j divides the larger x_(j+sT), contradicting coprimality. This proves the theorem.

The Cantor-series remainder recurrence is standard background (Hancl, On the irrationality of Cantor and Ahmes series, https://publi.math.unideb.hu/paper/982/download/). No external irrationality theorem is used; novelty against all literature is not certified.

## 2. All single-ray limits excluded

Consider any sequence of even unitary perfect numbers with a=v_2(n) tending to infinity, at most r repeated odd bases and at most L0 ordinary leaves, with r,L0 fixed. Repeated bases and exponents may vary. Every membership-stabilized diagonal limit of the ordinary forest has at least two inequivalent infinite rays, where rays are equivalent if they share a tail.

Proof. Let Z consist of the odd prime-power labels, S the repeated odd bases, and P the ordinary primes. Exact balance gives each ordinary p one supplier. Ordinary children of p are the prime factors of p+1 outside {2} union S, all with multiplicity one. Edges go down to smaller labels and each child has at most one ordinary parent. Select one child at each internal vertex, obtaining disjoint upward paths, one per leaf. Along each, y-1>=2(z-1). The sum of reciprocals of labels >H along each path is <=2/H for integer H>=3; repeated labels contribute <=r/H. Thus the odd-component tail is <=D0/H where D0=2L0+r. This tail estimate holds also for any finite abstract downward-closed ordinary forest with these properties, irrespective of source balance.

Stabilize membership of each fixed repeated base and odd label. Closure and uniqueness of ordinary parents persist; the limit has at most L0 leaves and r repeated labels. Finite-cutoff abundance products converge to the limiting product with uniformly bounded omitted contribution <=2D0/H, since the exact odd abundance is 2/(1+2^-a). Thus the limit product is 2. A finite odd-label product cannot be 2: valuation at 2 of its numerator is at least the number of labels while the denominator is odd, forcing at most one label, whose product is <2. The ordinary limit is infinite. Every ordinary vertex descends to a leaf, so the ordinary support is a union of at most L0 upward paths. There are at most L0-1 branch vertices when nonempty, by applying edge counting to finite downward closures of arbitrary branch vertices. Thus rays are eventually unary. If there is exactly one inequivalent infinite ray, only finitely many ordinary vertices lie outside its unary tail and only finitely many repeated labels survive. The tail abundance must then be rational (2 divided by a finite rational product). Its distinct primes satisfy the relation of Section 1, a contradiction. Each infinite ray separately has irrational abundance, even for arbitrarily mixed multipliers. The two limiting rays may belong to the same actual source or merge in the finite solutions at escaping vertices. No bound on L0 is proved.

## 3. Effective localization

For fixed r,L0>=0 and m>=1 there exist computable H,A such that every solution as in Section 2 with a>=A has two vertex-disjoint upward paths of m vertices each starting at distinct actual leaves, all labels <=H. To prove this and compute a bound, for H=3,4,... enumerate all cutoff data: S subset of odd primes <=H of size <=r, P subset of odd primes <=H disjoint from S, at most one power q^E<=H (E>=2) for each q in S, permitting omission. Require ordinary child closure with multiplicity one, unique ordinary parents and <=L0 leaves. Discard data with the stated pair of paths. Retain only data whose exact rational product F_H satisfies

    2-(1+2D0)/H <= F_H <= 2.

At the first cutoff without survivors output H and A=ceil(log_2(2H)). For an actual solution with a>=A the cutoff satisfies the closure constraints (children smaller, and a repeated base >H cannot divide p+1 for p<=H). The abundance test follows from 2-F<=2^(1-a)<=1/H and F-F_H<=2D0/H. If survivors existed for arbitrarily large H, diagonal stabilization and the same uniform tail estimate at each fixed cutoff would give a limit of abundance 2, at most L0 leaves and r repeated labels. No stated pair of paths could occur, since it would stabilize in sufficiently late candidates. Two inequivalent infinite rays would supply such a pair, so the limit would have exactly one ray, excluded by Section 1. Hence enumeration terminates. It has not been run to obtain concrete H,A. This yields an absolute a-bound within the subfamily forbidding the stated pair, not within the full original H2 domain.

## Scope and verification
Elementary paper proof M; no finite computation or external theorem needed. check.py is a finite regression comparing forward transitions and independently computed reverse transitions, and testing affine permutations; result cases=946 edges=18531 cycles=1723 PASS. Applies to both e parities, 8|e siblings and varying repeated bases; Section 1 even has no finite-support hypothesis. Sections 2-3 still require fixed r,L0. Multiple irrational ray products may multiply to a rational number; no global bound for L,K,X,a. No Lean/kernel/checker verification or official merge. Full ledger, novelty, PR/lease and exact resource allocation audits incomplete.

Sources: original https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; R2 https://github.com/lefttosolve2/open-math-agents/pull/169273 ; upper https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2 . Research main read at a91780630dba8589a3664d89888ba6bfd0128b5e.
