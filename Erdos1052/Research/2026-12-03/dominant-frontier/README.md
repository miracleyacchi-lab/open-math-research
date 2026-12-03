# Erdős 1052 — dominant-frontier windows and effective bounded-return caps

2026-12-03 JST. M = mathematical proof using the stated external theorem; C = exact computation; O = open. Original H2 remains open. No claim of an unconditional exponent bound or literature-wide novelty.

## Provenance

Start-of-turn shared index request returned HTTP429 (`gitmon refuses to schedule us: fail-fast:network`). Last confirmed historical index and ledger blobs are 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and 712acf203d3d0911fb9752bed7880e770dab355e, not asserted current. Target H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 are the prior pinned statements. Read the complete singleton-recurrence and reverse-ray reports; all 12 and 8 SHA256SUMS entries matched. Their prior computations are not counted as new. No further GitHub calls after the 429. No official submission, assignment, lease, beat or note changes.

External input: J. H. Evertse, *On sums of S-units and linear recurrences*, Compositio Mathematica 53 (1984), 225–244, Theorem 2, (13),(14), p.228; norm (2), p.226. https://www.numdam.org/item/CM_1984__53_2_225_0.pdf . Original PDF page images examined. Unlike the preceding singleton proof, we use Theorem 2 for arbitrary integer coordinates, retaining the factors measuring prime parts outside S. The theorem is not restricted to S-units. The Erdős Problems and Left to Solve public records still list the general problem open (https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052). No external claim of a solution to our H2 is used.

## 1. Definitions and preliminary estimates

Ordinary primes are primes other than 2,5. A complete ordinary forest has distinct ordinary labels, each vertex v has children exactly the ordinary factors of v+1, all of exponent one, each child has at most one parent, and v+1=m_v product(children), m_v=2^h 5^t, h>=1,t>=0. In an increasing prefix ending at p, the boundary consists of its vertices with no parent yet included. Its product is R=p Q (p must be a root) and its ratio is F_p=N/(p Q), N=product of the smooth multipliers. In any finite prefix the formula follows by cancellation, even if it is not an entire forest component.

The uniform tail estimate of the preceding report is recalled with proof. Choose one child per internal vertex and partition into upward paths from distinct leaves. Along each path v_next-1>=2(v-1), so the reciprocal sum above 2^m is <=2/2^m. Leaves have w-1 with w=2^h5^t. At most (m+1)^2 leaves <=2^m, and the full path above a leaf w-1>2^m contributes <=4/w. For 2^j<=w<2^(j+1), at most (j+1)^2 possible exponent pairs. Hence

  U(m)=[10(m+1)^2+16(m+1)+24]/2^m

bounds sum of reciprocals above 2^m, even in an infinite forest. Thus the tail above z is O(log^2(z)/z); product convergence is uniform. For infinite product T, 1-F_(<=z)/T <= sum_(v>z) 1/v.

For a finite set S of rational primes define n_S=|n| product_(l in S)|n|_l, the part of a nonzero integer n supported outside S. Evertse's theorem, with K(field)=Q, places S union {infinity}, and subset of places {infinity}, implies: for fixed number of terms and epsilon>0 there is c>0 such that a vector of nonzero integers x_0,...,x_k, with no nonempty zero subsum, satisfies

  (product_i (x_i)_S) |sum_i x_i| >= c (max_i |x_i|)^(1-epsilon).

The constant is uniform in the integers. This specialization is precisely (14), with ||x||=max |x_i|. In particular r need not have prime support in S. For varying k<=K take the minimum of finitely many constants. Include primes dividing fixed A and B in S below, besides 2 and 5. No effectivity of c is claimed.

## 2. Dominant-root square-window theorem (M)

Let an infinite complete ordinary prime forest have rational product T=A/B>1 in lowest terms. Fix K>=1, C>=1, and 0<eta<1/(2K+2). There are only finitely many prefix cuts at p for which Q<=C p^eta and the number of vertices in (p,p^2] is at most K. No upper bound on Q itself or the number of roots is imposed.

Proof. Suppose arbitrarily large such p. Write V=BN and r=A p Q-V>0. In the window (p,p^2], a new vertex cannot have two children >=p: its label would be >=2p(p+1)-1>p^2. Any other child is an unused old root below p and hence a factor of Q. Each such root is used at most once. Thus the high vertices form disjoint paths: the optional old path from p and paths beginning at new vertices without high children. The effective multiplier at each step is a smooth multiplier times the product of the old low roots consumed there. These extra factors over the entire window have product dividing Q. A new path begins with L_j-1>p where L_j is its effective initial multiplier, not necessarily smooth.

On the path from p, put s0=sum_i 1/d_i where d_i is the cumulative effective multiplier after each new vertex (zero sum if no extension). On a new path j put u_j=sum_i 1/d_(j,i), where the first cumulative multiplier is L_j and the others multiply by subsequent effective multipliers. Then 0<=s0<1 and 0<u_j<2/p, since each multiplier is >=2. Telescoping path ratios gives F_(<=p^2)=N/[Q(p-s0)J], where J=product_j(1-u_j), U=sum_j u_j. These formulas use only high-child path structure; attachment of old low roots is included in the effective multiplier.

Put Z=A Q(p-s0)J - V and

  L=r-A Q s0-V U=Z/J+V(1/J-1-U).

The strict inequality F_(<=p^2)<T gives Z>0; since 1/J>=1+U, L>0. For p>=4K, U<=2K/p<=1/2, J>=1-U, and 1/J-1-U<=2U^2. As V<A p Q,

  0<L<=2Z+8 A K^2 Q/p,
  Z<= A p Q sum_(v>p^2)1/v,
  L=O_(A,K)(Q log^2(p)/p).                                  (1)

The at most K subtracted positive terms are AQ/d_i or V/d_(j,i). All denominators d satisfy d<=2p^2: old-path endpoint is d(p-s_partial), so d<=p^2/(p-1); new-path endpoint is d(1-u_partial), so d<=2p^2 for p>=3. Their outside-{2,5} parts divide Q, because every initial low root occurs at most once in a path. Consequently their common multiple D=lcm(all d) (D=1 for empty list) has outside-{2,5} part dividing Q and D<=4p^4 Q. The 2-part and 5-part are each bounded by 2p^2 separately. Define integer vector x0=Dr and x_i=-D times the corresponding positive term. Its sum is DL>0, and the sole positive coordinate is bigger than the sum of magnitudes of all negative coordinates. Thus no nonempty subsum vanishes, and max |x_i|=Dr<=4A p^5 Q^2.

For S={2,5} union prime divisors of AB, (x0)_S<=Q r_S. For each old-path term the outside-S part of D AQ/d is <=Q^2, and for each new-path term that of DV/d is <=Q. (The factor V=BN has no prime divisors outside S.) Hence product_i (x_i)_S <= Q^(2K+1) r_S. Applying Evertse gives

  Q^(2K+1) r_S D L >= c (Dr)^(1-epsilon),
  L >= c Q^(-2K-1)(r/r_S)(Dr)^(-epsilon)
    >= c' p^(-5epsilon) Q^(-2K-1-2epsilon).                    (2)

Here r/r_S>=1; no bound on the prime factors of r is needed. Combining (1) and (2) gives

  c' <= O_(A,K)(Q^(2K+2+2epsilon) p^(-1+5epsilon) log^2 p).

For Q<=C p^eta choose epsilon>0 with eta(2K+2+2epsilon)+5epsilon<1. The right side tends to zero, contradiction. For eta=1/[4(K+1)] one may use epsilon=1/16. This proves the entire theorem. It also includes K new vertices distributed across multiple distinct paths, not only a single high extension. The assumption of a bounded window population K is essential in this application; c depends on K. We do not take K to infinity in (2).

## 3. Effective exponent cap for recurrent dominant cuts (M)

Fix integers B0>=3, K>=1, C>=1, let d=4(K+1), eta=1/d. Call a prefix ending at p>B0 good if Q^d<=C^d p, i.e. Q<=C p^eta. Property D(B0,C,K) means no K consecutive high-prefix states are bad. It allows more than one high root at a good cut. For example the genuine two-leaf forest with labels 7 and 2^31-1 has D(3,1,1), since both are primes with smooth successors and 7^8<2^31-1. It fails the previous R(3,1). More generally, the preceding R(B0,K) implies D(B0,C,K) if C is the product of all ordinary primes <=B0. Thus this is a genuine enlargement of the bounded-return class.

Suppose an infinite forest with property D has rational product T. There are infinitely many good cuts, with at most K new vertices between consecutive good cuts p<q. If q>p^2 at arbitrarily large such p, the square-window theorem is contradicted. Thus eventually q<=p^2. Throughout (p,q], no vertex can consume two high roots >=p. If any new path starts without a high child, then at q the old high path and the new path still have separate roots >=p. Consequently Q(q)>=p, but goodness gives Q(q)<=C q^eta<=C p^(2eta)<p for large p, contradiction. Therefore all new vertices lie on the upward high path from p, and the only additional children are old roots <p. This holds between every sufficiently late pair of good cuts. Only finitely many low roots exist at the first such cut, each can be consumed once. Eventually all vertices follow one unary path with multipliers 2^h5^t. The preceding reverse-ray irrationality theorem then contradicts a rational product, even with an arbitrary finite prefix. This excludes rational products of all infinite forests in D, without a leaf-count or total-vertex cap.

For clarity, the reverse-ray theorem used here says a strictly increasing prime sequence p_(i+1)=M_(i+1)p_i-1 with M_i>=2 supported on a fixed finite prime set has irrational product prod(1+1/p_i). A concise proof: keep only multiplier primes J recurring infinitely often by dropping a finite prefix; B_i=product M_j. If p_i/B_i converges to U/D rational, let d be the J-free part of D. For large i, r_i=d(p_i-U B_i/D) is an integer in [1,d] coprime to every prime in J, since the normalized rational term is then divisible by every prime of J and p_i exceeds them. The recurrence r_(i+1)+d=M_(i+1)r_i determines its predecessor uniquely by stripping J factors. The finite set of infinitely recurring states has a surjective predecessor map, hence a permutation. The actual multipliers are eventually periodic. The affine map for a period is invertible modulo its starting prime, so some later iterate is a larger multiple of that prime, contradiction.

Effective gap. For fixed rational T>1, enumerate all valid ordinary low forests <=B0 below T. At a prefix with ratio F<T and gap g=T-F, include only next labels q up to the first of the following finite cutoffs. Either choose m(g) with T U(m)<g/2 and generate q<=2^m, or use the sharper cutoff below. If q exceeds the cutoff, every completion below T has gap >g/2 by its tail estimate. With either cutoff the next-label bound depends on g and fixed parameters, not the previous label. Require the prefix condition D and exact primality/unique child supply. Finite branching and König's lemma: an infinite branch has increasing integer labels, and if its product limit L<T, the cutoff is uniformly bounded (take minimal m(g) in the first version). Hence L=T and the branch is an infinite forest in D, impossible by the theorem. The tree terminates and half the smallest visited gap is a positive computable delta(B0,C,K,T). Resource caps in a concrete implementation must return OPEN, not a certificate.

Sharper finite-search tail. At consecutive good cuts p<q with p>C^2 and p>B0, if q<=p^2 then C p^(2eta)<p, so all new high vertices lie on the path from p. Thus q>=2p-1. If q>p^2 this inequality is automatic. The initial run after any high label v>max(B0,C^2+1) until the first good cut contains at most K labels (or the forest ends within K). Each next good cut has label minus one at least double that of its predecessor. Grouping the labels between these cuts, including terminal bad suffix, gives sum_(x>=v)1/x<=3K/(v-1). Therefore a safe finite candidate bound is max(B0,C^2+1,floor(1+6KT/g)); larger next label gives tail <g/(2T). This is the bound used by gap_search.py.

Application to H2. For actual positive exact balance, F(P)=2/[(1+2^-a)(1+5^-e)]. If P has D(B0,C,K), compute delta0=delta(B0,C,K,2) and choose L0 with 6*2^-L0<delta0. Then a<L0 or e<L0. In the latter case X<=e<L0. All vertices of the five-source forest D5 are <=5^e+1. After B1=max(B0,5^L0+1), every high prefix of the binary forest D2 is the restriction of a full high prefix, with the same largest vertex p, and its other-root product is no larger. Hence D2 satisfies D(B1,C,K); we only claim this after that enlarged threshold, not arbitrary heredity under component deletion. For 1<=x<L0, T_x=5^x/2^floor(log2(5^x)) is rational >1. Compute delta_x=delta(B1,C,K,T_x). Since F(D2)=T_X/(1+2^-a) and gap <2*2^-a, choosing A_cap>=L0 with 2*2^-A_cap<min_x delta_x proves a<A_cap. Empty x range means no second case. All computations can use integers and fractions; no numerical value for the subspace theorem constant is required. This gives a cap for fixed B0,C,K without a separate bound on X,e,local charges, leaf count or vertex count. It does not prove a universal choice of B0,C,K. In particular for every fixed triple, all sufficiently large-a actual solutions must violate D, i.e. exhibit K consecutive high cuts with Q>C p^eta. This is an unconditional necessary property of divergent solutions, not their exclusion.

## 4. Exact controls (C)

Generated 240 genuine complete prime forests and 480 explicitly relaxed integer models. All 720 cut identities have Q>1; 1,538 window vertices, 1,131 old low-root attachments, 1,004 new paths, 542 cases with nonsmooth denominator and 599 with nontrivial outside-S prefactor. All 720 upper estimates checked. The verifier independently checks prime factorizations, reconstructs path deficits from endpoint ratios instead of the generator's cumulative recurrence, and checks denominator, nondegeneracy, and outside-S inequalities. Models use their finite total product as a test target and a nonempty tail beyond p^2, not an alleged infinite rational prime forest. These tests do not prove Evertse's theorem or an unconditional exponent bound.

12 gap searches closed, 389 visited nodes, 345 edges, 28 admitted good states with multiple high roots. An independent prime sieve and BFS using integer root products (rather than the smooth-child subset generator) agrees on all counts and exact gaps. Example B0=3,C=7,K=2,T=2 has delta=15/143; e>=41 implies a<=4 by the exact inequality 2-F(P)<=2(2^-a+5^-41+2^-a*5^-41). This is only a bound for that extra structural class and is not counted as a disjoint H2 exclusion. Genuine large two-high-root example above verified by exact trial factorization. See verification.json, gaps.json, independent.json. Standard library Python 3.10+. No Lean/lake executable found, no new kernel acceptance or axiom audit. No official PR changes.

## 5. Scope (O)

The other-root product can now grow as a small positive power of the largest root. The proof does not exclude an infinite forest with two or more comparable large frontier roots persisting indefinitely, nor arbitrary long intervals with no good cut. In particular the constants cannot be made independent of K by the current argument. No unconditional cap on a has been derived. Future work should control this persistent multi-root regime using the exact two-source equations, rather than merely enlarging fixed B0,C,K or carrying out finite congruence exclusions.
