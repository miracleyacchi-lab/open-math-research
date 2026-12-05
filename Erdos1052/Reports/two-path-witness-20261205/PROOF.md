# Erdős 1052 — effective rational separation of a single prime path, and two-path witnesses at arbitrary cutoffs

2026-12-05 JST. M: mathematical derivation. C: executed exact finite regressions. P: elementary Lean candidates. O: original H2 remains OPEN.

## 1. Domain and provenance

Use exact FiveSupport E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where a,e>=1 and P is a finite set of distinct ordinary primes outside {2,5}. Unique ordinary supply gives disjoint complete downward prime trees. Each p satisfies p+1=2^h 5^w prod_child q with h>=1,w>=0. F(S)=prod_(p in S)(1+1/p); F(P)<2. As usual X=v5(2^a+1)+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h=floor(log2(5^X)).

Starting ledger 54e902752bc0a01b086ec9991f59b96819e715dc (2395 lines), exact saved H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623, source pointer 2af18641bc79b67323f67bc34727402349b5560e and VERIFICATION bcec3ec0a1c0ed584594f683baf2ca583a594cfb retrieved. Reviewed previous two-sign-frontier and the subsequent leaf-packet-attribution (53a537a06ec0ec921fb040b76d4e6bf9c69db0f3), low-transfer-cone (d6545b778e31142ecd292bb36a2eeafc1de96ceb), weighted-forest-alphabet (390d0e073bf6ae19d4dfa6351c71ed7bbe026b6f), support-antichain, recurrent-path (81a3c2bcfa478e3d783c3737b76f1cbcc2902994), Hankel-rank, and original unrestricted prime-ray irrationality (Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md, a1a10db15bbd25d4c8230ed0fe81f08b15b26b96). Targeted continuity review, not an exhaustive line-by-line reproof of all archived work or a literature priority claim. Public https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052 checked OPEN. The prior single-ray irrationality, finite-state reverse uniqueness, path abundance estimate and uniform smooth-leaf tail are inherited. New steps: effective TWO-SIDED rational gap for finite paths via an exact exit bound and finite search; explicit finite-state height bound; arbitrary fixed prefix plus one path; two disjoint finite path witnesses beyond every fixed cutoff without bounding total transfer or number of leaves; pair-valued packet attribution.

## 2. Finite rational gap for one prime path

An ascending prime path has primes p_0<p_1<...<p_l (all ordinary) and integer m_i>=2 with p_i=m_i p_(i-1)-1. Multipliers may include siblings of the chosen path, and need not be smooth or bounded. Put A_0=1, A_i=prod_(j<=i)m_j. Then
p_i/A_i=p_0-sum_(j<=i)1/A_j>p_0-1.
Inclusive path product is (p_0+1)A_i/p_i; excluding its starting vertex it is p_0 A_i/p_i. In either case write G_i=c A_i/p_i, with c=p_0+1 or p_0. Along actual paths G_i is increasing. More generally the same formulas hold for any fixed positive integer c. Fix a rational target T=U/V>1 in lowest terms. Define integer residual
z_i=U p_i-V c A_i.
The sign gives the side of the target and
T-G_i=z_i/(V p_i), z_(i+1)=m_(i+1) z_i-U.               (1)

We assume equality G_i=T is impossible for all admitted paths (including length zero). This is checked at every later application, not asserted for all rational numbers and starting vertices. We may restrict subsequent vertices to exceed any fixed cutoff B; this only reduces the path family.

### 2.1 Explicit finite height bound for the bounded residual states

As long as 1<=z_i<=U, an edge staying in this interval must have m<=2U. The inherited unrestricted prime-ray irrationality already implies that the finite-branching prime tree of these states has no infinite path; hence it is finite by Konig. Here is an explicit bound, rederiving the needed reverse-uniqueness mechanism for finite words.

Let p_0<=B0, B0>=3. Let S be the primes <=2U and call r in S saturated at step i if v_r(A_i)>v_r(U). At most
J=sum_(r in S)(v_r(U)+1) <= 2U+floor(log2 U)
edges can use a prime that is unsaturated before the edge. For each r, each such use increases its accumulated exponent by at least one; this accounts for all exceptional edges by union bound. Other edges use only primes already saturated. Once p_i>2U, every label on the remaining path exceeds every r in S. Initial labels <=2U are harmless; the first higher label is <=max(B0,4U^2), since the multiplier on a bounded-state edge is <=2U.

Between two exceptional edges the saturated set S0 is fixed. Put g=prod_(r in S0)r^v_r(U), D=U/g, u_i=z_i/g. These are positive integers <=D because g divides U and A_i. Each u_i is S0-free: u_i=(U/g)p_i-Vc(A_i/g) is a unit modulo each r in S0. Also u_(i+1)=m_(i+1)u_i-D, with S0-smooth m. The target u_(i+1) determines its predecessor and m uniquely by factorization of u_(i+1)+D into its S0-part and S0-free part. Thus the finite directed graph on states 1..D has indegree at most one. A path is nonrepeating, or begins on a directed cycle (it cannot enter a cycle from outside), may traverse that cycle and then exit into a nonrepeating tail. On the cycle the multiplier word repeats. Composition over a cycle is an affine permutation modulo the first prime p of the segment, since p>2U and all cycle multipliers have prime factors <=2U. Within p repeated periods a later label is divisible by p, impossible for strictly increasing primes. Cycle and tail therefore require at most D(p+1)<=U(p+1) edges. This includes the acyclic case.

An explicit maximum-label bound is obtained as follows:
P_0=max(B0,4U^2,2U);
P_(j+1)=P_j*(2U)^[U(P_j+1)+1], j=0,...,J0,
where J0=2U+floor(log2 U).
Every bounded-state path label is <=P_(J0+1): each of at most J0+1 regular segments, followed if necessary by an exceptional edge, has at most U(P_j+1)+1 edges, and each multiplier <=2U. This extremely large bound is a proved termination bound, not a practical recommendation to scan up to it. No unproved cutoff on label size or path length is used.

### 2.2 Exact exit bound and crossing bound

If at any state z>U then every subsequent endpoint remains below T. Indeed the maximum multiplier-tail contribution is obtained by bounding the normalized reciprocal sum by 1:
G_future <= c A/(p-1),
so T-G_future >= (z-U)/(V(p-1))>0.                          (2)
If z<0, G_future>=G_current>T, so the current gap -z/(Vp) is a lower bound forever.

At a bounded state (p,z), 1<=z<=U, terminating now costs gap z/(Vp). An edge leaving on the positive side z'=mz-U>U requires m>=m0=floor(2U/z)+1. Its entire subsequent gap is bounded below by
(mz-2U)/(V(mp-2)).
The function is increasing in m on this range, because cross-multiplication gives difference numerator
2(m-m0)(U p-z)>=0. Hence the uniform exit gap is
**(m0 z-2U)/(V(m0 p-2))>0.**                              (3)
This bound safely includes even composite possible first-exit labels. It is a lower bound, not a claim of exact minimum.

All remaining edges have 2<=m<=floor(2U/z), a finite range. Enumerate those for which mp-1 is an admitted prime. A negative z' gives the exact positive crossing gap -z'/(V(mp-1)); z'=0 is excluded by the no-equality hypothesis; a positive z' stays in [1,U] and is recursively explored. The bounded-state tree is finite by 2.1. The minimum of the positive termination, exit and crossing gaps at all its nodes, together with (2) and the initial-above case when appropriate, is a rigorously computable rational delta(T,p0,c,B)>0 such that **|G_l-T|>=delta for every admitted finite path, of arbitrary length and multiplier magnitude**. No primality condition on the multipliers. This strengthens qualitative irrationality to an all-size effective two-sided finite gap. Alternatively a coarse below-target gap from P*=P_(J0+1) is 1/[2V(2U+1)P*], by taking the first exit, A<=p/(p0-1), and (mz-2U)/m>=1/(2U+1). Above-target crossing then occurs at a bounded prime, giving a coarse two-sided gap as well. The exact finite search is far smaller in tested examples.

## 3. Uniform separation for a finite prefix plus at most one path

Let R>1 be a rational that is NOT the product F(A) of ANY finite set A of ordinary primes (empty included). Two target classes here:
- if R's reduced denominator has only prime factors 2,5, equality is impossible for nonempty A, because the largest ordinary prime p in A divides the denominator but none of the numerators q+1. For q<p, q+1<p since q,p odd distinct; also p does not divide p+1.
- R=2/(1+5^-e)=2*5^e/(5^e+1), e>=1: v2(R)=0 while every nonempty ordinary F(A) has positive v2. R>1.

Fix any integer cutoff B>=0. Consider an arbitrary subset A of ordinary primes <=B and at most one extra ascending prime path of vertices >B. The extra path may start at a new prime >B, or be the continuation of a starting vertex p in A (exclude that vertex from its extra product). Empty extra path is permitted. All labels in the selected set are distinct. We do NOT require that this relaxation itself be an entire genuine closed forest.

There is a computable rational **delta_B(R)>0** for which every such product C satisfies
**|C-R|>=delta_B(R).**                                    (G)

Proof: finitely many possible A. Let f=F(A), T=R/f. By no equality T!=1. If T<1, any extra path has product >=1 and C-R>=f-R>0. If T>1, an empty extra path has gap R-f. For continuation from p in A use Section2 with c=p, all future vertices>B. For an independent path starting at p>B use c=p+1. Its inclusive product is <=(p+1)/(p-1)=1+2/(p-1), by the normalized telescoping identity. If p>1+4/(T-1), its product is <1+(T-1)/2, with gap >=(T-1)/2. The remaining possible starting primes are in a derived finite interval. Apply Section2 to all of them. Equality at any visited state would give a finite ordinary-prime subset with product R, excluded by hypothesis. Multiply each path gap by f and take the minimum over finite A, possible starts, empty path and large-start tail. This proves (G) with an explicit terminating algorithm. No assumption about bounded total prime count or smooth charges.

## 4. The two-path witness theorem, independent of total transfer

Any finite genuine complete forest S, with distinct ordinary labels and F(S)<2, admits vertex-disjoint ascending paths partitioning all vertices: choose one child at every nonleaf. Each path begins at a genuine leaf ell=2^h5^w-1. Its product <=(ell+1)/(ell-1)=1/(1-2/(ell+1)). This includes arbitrary siblings along the path. Because actual leaves are distinct, their exponent pairs (h,w) are distinct.

For L=2^b, b>=1, the sum of 2/(ell+1) over all leaves >L is bounded by the full smooth-grid tail
s_b = sum_(h>=1,w>=0,2^h5^w>2^b) 2/(2^h5^w)
    < (4b+5)/2^b.                                         (S)
Proof: for each w=0..b the geometric h-tail is <4/2^b; for w>b the total is 5^-b/2<=2^-b/2. This uniform bound was available in earlier tail work; no bound on transfer is needed.

Fix R,B as in Section3. Choose b with L=2^b>=B and 2*(4b+5)/2^b<=delta_B(R)/4. Such an integer exists and can be computed by increasing b. Then:

**Theorem. If |F(S)-R|<=delta_B(R)/4, EVERY leaf-started vertex-disjoint path partition of S has at least two distinct paths each starting at a leaf <=L and containing a vertex >B.** (TW)

Suppose not. All vertices <=B form A. Outside A, the paths starting at leaves <=L contribute at most one path tail (possibly a whole new path with first vertex>B). Put C=F(A) times this one extra path product. It satisfies (G). The remaining vertices form whole high-leaf paths, their leaves >L. Their product F_hi<=1/(1-s_b), because product(1-x)>=1-sum x. Here s_b<1 (the chosen b may be increased to ensure this; indeed delta_B(R) can be reduced to <=1). Thus
0<=F(S)-C=F(S)(1-1/F_hi)<=F(S)s_b<2 s_b<=delta_B(R)/4.
Triangle inequality and the closeness assumption give |C-R|<=delta_B(R)/2, contradicting (G).
This is an actual two-disjoint-path constraint, not a statement that two infinite connected components exist when infinitely many leaves are allowed. The low leaves or their paths may depend on B; the path tops need not be true source roots. No new general multi-ray irrationality theorem is claimed.

## 5. Application to the original H2 without any transfer bound

F(P)=2/[(1+2^-a)(1+5^-e)].
For each fixed B compute delta_B(2) as above (reduce to <=1 if desired). Choose E0>=1 with 2*5^-E0<=delta_B(2)/8. For e>=E0 and a large enough that 2*2^-a<=delta_B(2)/8, |F(P)-2|<=2(2^-a+5^-e)<=delta_B(2)/4.
For e<E0 there are finitely many rational targets R_e=2/(1+5^-e), all >1 and satisfying the no-equality test by their dyadic valuation. Compute delta_B(R_e) for this finite set. Then choose A0 so 2*2^-A0<=min(delta_B(2)/8,min_(e<E0)delta_B(R_e)/4), ignoring an empty minimum. Choose common L from Section4 using the minimum of these deltas. Thus:

**For EVERY B there are effectively computable A0(B),L(B) such that in EVERY exact E (hence original H2) with a>=A0(B), every leaf-path partition has two disjoint paths starting at distinct leaves <=L(B) and reaching labels >B.**

This holds uniformly for ALL e>=1 and actual X, without a bound on leaf count, depth, branching, or a/e ratio. For fixed B it excludes large-a supports whose contribution beyond B is concentrated in a single path from the derived finite leaf set, even if there are arbitrarily many other vertices in high-leaf paths. It strengthens the older compactness consequence for a single infinite ray plus finitely many other vertices by an effective finite-cutoff statement; it does not exclude all multiple-path or infinite-leaf possibilities.

Example from the executed audit: B=7, R=2, delta_B=2/49 and L=16384. In original H2 e>=41, a>=8 gives |F(P)-2|<=2(2^-8+5^-41)<(2/49)/4. Thus every such actual support has at least two paths from leaves <=16384 reaching labels >7. This small-cutoff example is an illustration, not claimed to improve all earlier specific forced-small-leaf lists. Generality in B is the substantive result.

## 6. Strengthened packet witness and pair attribution at bounded charge

Consider the genuine base or prime-power packets of Section1 of leaf-packet-attribution. For beta=2 or5, gamma=7-beta, n=b*u, b dyadic, take base Q=beta^N+1 with N=b, or layer Q=(beta^N+1)/(beta^m+1), N=mq with m=b*q^(i-1), q odd prime. W=v_gamma(Q)+sum_(packet forest) v_gamma(p+1) <=K for fixed K>=1. The marked layers are those with W>0 or m<=J, J=3K+1 for beta2, K+1 for beta5, as in the prior gap theorem. We need not re-prove the earlier charge-cover and pure-layer exclusions.

Let f=Q/beta^D, D=N for base or N-m for layer. Exact packet cancellation gives T=f F(S)=gamma^W/beta^z, integer z=D-H. Since 1/2<f<=3/2 and 1<=F(S)<2, 1/2<T<3, so -1<=z<=J (2 gamma^K<=beta^J). For a base T>1 and |F-T|<3 beta^-N. For a layer with m>J and W>0, T!=1; if T<1 then its rational denominator gives 1-T>=beta^-J, but T>=f>1-beta^-m, contradiction. Thus T>1, and |F-T|<2 beta^-m. At any fixed m the more appropriate target R=T(1+beta^-m)=(1+beta^-N)F>1 has beta-power denominator and |F-R|<3 beta^-N, since F<2 and beta^-N<=1/2.

Fix K,B. Take finite set of all T>1 with W=0..K,z=-1..J and T<3; compute their minimum delta0= min delta_B(T)>0. Choose integer M>J with 2 beta^-M<=delta0/4. Marked layers with m>=M have W>0 and their closeness to T is guaranteed. For the finitely many m<M, W,z in the same range (now include T<=1), take every R=T(1+beta^-m)>1 with R<3. Compute the positive minimum delta1 of their gaps, omitting empty sets. All these targets have only beta-power denominators. Choose N0 with 3 beta^-N0<=min(delta0,delta1)/4 and a common L from Section4 using this minimum. There is no circular choice: M uses delta0 only, then the small-m list is finite. Base packets and all marked layers with N>=N0 now satisfy (TW), using the appropriate target and common L.

**At any fixed charge cap K and any cutoff B, every sufficiently high-index marked prime-power packet, and every sufficiently high-index base packet, has two vertex-disjoint leaf paths starting at distinct leaves <=L_beta(K,B) and reaching labels >B, in every path partition.** No upper bound on number of ordinary vertices/leaves or actual host transfer is required. For B=0, in particular, two distinct leaves in a finite alphabet, not merely the one prior witness.

Cross-solution consequence: by the prior leaf-packet-attribution reduction, an infinite family at bounded X and unbounded binary a has infinitely many distinct marked binary packet labels. Discard the finitely many labels N<N0. Each remaining packet contains a pair of distinct leaves in the finite alphabet ell<=L_2(K,0), ell+1=2^h5^w, w<=K. Therefore **one fixed PAIR of distinct leaves occurs in infinitely many distinct marked packet labels**. For every other fixed B there is a pair with disjoint paths beyond B in infinitely many such packets (not necessarily the same pair for all B). In particular if distinct marked packets across a family share at most one leaf, the family at bounded X is finite: at most binom(|alphabet|,2)+N0 marked labels, and prior finite label encoding bounds the number of exponents. This is a cardinality bound, not an explicit numerical bound on the maximum label without further information. More generally, finite attribution multiplicity for every pair suffices; single leaves may repeat arbitrarily often. In the unbounded-X dichotomy of the previous report, replace the alternative 'one fixed leaf in infinitely many labels' by 'one fixed pair of leaves in infinitely many labels', for each source independently, provided its relevant packet charges stay bounded along the subsequence. No proof of finite pair attribution for actual H2.

## 7. Executed verification and limits

Primary audit.mjs commit 84850d2656bad0e730df159ea0dc1b4cd5e9f37a, exact readback blob c269515db42483ab11d8bca5839c3c39e265b393, verification.json commit 1509867ab7a26975f9094f732967b3d4b09e3a83 blob 9cfc445da17d4f3eff9680802d3ed24e3d7dd85e. Two actual identical JS BigInt runs:20 target/cutoff certificates (10 rational targets at B=0,7),50 prefix subsets,226 start cases,185 bounded residual states,1290 trial edges,199 prime edges,90 crossings,185 exit bounds,1817 distinct primality tests,1110 exit monotonicity controls,4141 sampled direct-product path checks,42 exact high-leaf partial grid tail comparisons,7 path controls in three known E balances outside H2. All primality tests in this execution use exact trial division; safety guards did not trigger. Separate Python Fraction/SymPy prototype executed in the local container reproduces all 20 delta, L, prefix/state/edge and maximum state-prime entries exactly (tested prime sizes small; prototype not uploaded as a separate file). Do not claim exhaustive numerical exploration of all possible H2 values of K,B or all prime forests. Both JS files read back. Finite regression checks do not replace the symbolic proof.

Sample certified lower gaps and sufficient L (not asserted optimal):
R=5/4, B0:1/820, L1048576; R=25/16,B0:7/496,L65536; R=2,B0:2/7,L2048; R=2,B7:2/49,L16384; R=25/13,B7:43/455,L8192. Full table in verification.json. Reproduce: node audit.mjs > actual.json, cmp verification.json actual.json.

Arithmetic Lean candidates ResearchVerification/Erdos1052/TwoPathWitnessArithmetic.lean, source commit b9b938cebee5f6679361385be955ef4e66e8bb86, exact readback blob efb0e3465f722a8f4d578d959a04e1af9c113f25. Active import commit 4f57a0220a23c9dfc4fc2914f260724d34eaf2be, immutable readback root blob ff6e4b0cc722a2ea9a10a5b18e85d97df80c2a9a. Three elementary arithmetic helpers only (residual step, exit cross-product identity, quarter-gap contradiction), not formalization of the finite-state or forest theorems. Local command-v lean/lake returned absent. Previous LeafPacketAttributionArithmetic exact run47479166251 at eee2c7823aff102941e45cfc5447e52ff2ee5e50 independently queried completed success; prior evidence only. Current new CI status to be recorded separately.

O. Original H2/#1052 OPEN. Neither two-path growth nor repeated pair attribution has yet been excluded for genuine exact source factorizations. No absolute a,e,X bound, no complete proof, no claimed progress percentage. No official checker/submission, assignment, lease, beat/note changes or old-repository writes.
