# Whole cancellation on arbitrary disjoint ancestor-admissible blocks

2026-12-06 JST. **M: paper proof, independently reviewed. C: exact finite checks. Original H2 and Erdős #1052 remain OPEN. No new Lean kernel acceptance.**

Start main: `0278529680b8d3d7e14a8ff8c53a6eaccf0894f3`; start ledger blob: `467ee0c68351ae9576249bccde396999b3d52240`. This continuation incorporates both [weighted-cancellation-codes](../weighted-cancellation-codes-20261206/PROOF.md), proof blob `4a4796b2b4d370a5150beae58931f76e920f00f9`, and the concurrent [weighted-chain-cancellation](../weighted-chain-cancellation-20261206/PROOF.md), proof blob `b6faa04eae8e79944efd56bed915cfee4950f539`.

The new statement extends the all-pair cancellation estimates from individually removed roots to **nonempty disjoint blocks of arbitrary depth, branching, and size**, provided each block is independently ancestor-admissible at the same base cut. The Q-scale exponential tail retains its previous formula. The mean exponent changes because adjacent block differences need not equal one. This does not resolve the source-forcing problem or control arbitrary dependent chains.

## 1. Source definitions and the genuinely retained initial condition

Assume the exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,\tag{E}
\]

where a,e>=1 and P is a finite set of distinct primes outside {2,5}. Ordinary-prime valuations give unique supply; children strictly decrease, so the ordinary vertices form two disjoint complete source forests. H2 has further conditions, including e>=41 and `Odd e -> e % 6 = 1`. This implication includes even e. The exact archived target is [target_H2.txt](../../Research/legacy/phase9/target_H2.txt), based on Lean blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`.

Choose (beta,gamma,n)=(2,5,a) or (5,2,e). Put Q=beta^n+1, c=v_gamma(Q), and let S be its actual complete forest. Its original root product R_source satisfies

\[
\gamma^cR_{\rm source}=Q.\tag{1}
\]

Each row is p+1=beta^(b_p) gamma^(c_p) product(children). Let H(J),W(J) be the sums of b_p,c_p over J, and F(J)=product_(p in J)(p+1)/p. Define

\[
d=n-H(S),\qquad k_*=c+W(S),\qquad
t=\gamma^{k_*}-\beta^d.
\]

The existing exact source identities give d,k_*>=1,

\[
1\le t<\beta^d\le\beta^n<Q,\qquad \gcd(t,10)=1,
\qquad F(S)<2.\tag{2}
\]

For an ancestor ideal A, its remaining forest I=S minus A is a union of complete descendant trees. Put h=H(I), w=W(I), R=product of remaining roots, V=beta^h gamma^w, and

\[
\Delta_A=V-R,\quad
u_A=\gamma^{k_*-w}R-\beta^{d+h}>0,\quad
g_A=\gcd(u_A,\Delta_A)=\gcd(t,\Delta_A)\mid t.\tag{3}
\]

The dual identity is u_A+gamma^(k_*-w) Delta_A=beta^h t. The actual source condition (1) is retained, and yields the exact prefix identity

\[
\boxed{\beta^{H(A)}u_A=QF(A)-\beta^n
=1+Q(F(A)-1).}\tag{4}
\]

In particular u_empty=g_empty=1. At the full cut, Delta=0 and u=g=t. The initial and terminal cuts are different boundaries. Equations (1) and (4) are inherited source arithmetic, not new discoveries.

## 2. Arbitrary admissible blocks and their exact denominators

Fix an ancestor ideal A0 and its remaining frontier. Choose r>=1 sets B_1,...,B_r satisfying all of the following:

- each B_i is nonempty and is contained in S minus A0;
- the B_i are pairwise disjoint;
- every A0 union B_i is an ancestor ideal.

Each block can be disconnected, have many vertices, and branch to arbitrary depth. All unions

\[
A_J=A_0\cup\bigcup_{i\in J}B_i,
\qquad J\subseteq[r],
\]

are valid ideals. Define g_J=g_(A_J). Blocks which only become admissible after another selected block is removed are not included in this hypothesis.

Write the reduced block abundance as

\[
F(B_i)=\frac{a_i}{b_i},\qquad E_i=a_i-b_i>0.
\]

**Exact denominator lemma (inherited).** The denominator b_i is the product of the base-frontier roots consumed by B_i. In particular

\[
b_i>1,\quad\gcd(b_i,b_j)=1\ (i\ne j),\qquad
T=\prod_i b_i\mid R(A_0),\qquad T\le Q.\tag{5}
\]

To prove this, multiply all rows belonging to B_i. Each ordinary factor internal to B_i cancels once. The surviving denominator vertices have no parent in B_i. Admissibility puts them in the base frontier. The surviving ordinary numerator vertices are children exposed below B_i; unique supply prevents any cancellation with a denominator root. Smooth factors use only 2 and 5 and cannot cancel ordinary denominators. Disjoint blocks consume disjoint root sets. Nonemptiness and admissibility ensure at least one such root per block.

Remaining root products decrease under a one-vertex removal: the factor is (p+1)/(M_p p)<1, with M_p>=2. Thus R(A0)<=R_source<=Q. These are proved bounds, not an imposed exponent or height cutoff. They also show r is at most the base-frontier root count. Large block depth alone does not force large r.

For J subset [r], abbreviate F_J=product_(i in J)a_i/b_i and T_J=product_(i in J)b_i. The empty products are one.

## 3. All distinct pairs, including incomparable selections

For J!=K, reduce F_J/F_K=A/B and define D(J,K)=|A-B|. The two-cut identity from the earlier report gives

\[
\gcd(g_J,g_K)\mid D(J,K).\tag{6}
\]

For completeness let mu_J=beta^(H(union B_i)) gamma^(W(union B_i)), and write V0,R0 at the base. Exact replacement gives

\[
\mu_J\Delta_{A_J}=V_0-R_0F_J.
\]

A common divisor m of g_J,g_K divides both right sides, and is coprime to V0 by (2). Their combination B(V0-R0F_J)-A(V0-R0F_K)=(B-A)V0 proves (6). No inverse of an ordinary root or block denominator is assumed.

**Theorem 1 (signed pair separation).** For all distinct J,K,

\[
\boxed{0<D(J,K)<T_{J\triangle K}.}\tag{7}
\]

Put U=J minus K and Z=K minus J. Their corresponding vertex sets are disjoint. Their abundance products are unequal: at the largest ordinary prime in the symmetric difference, the cross-multiplied equality would have that prime on one denominator side but no divisible factor on the opposite side. Every other differing odd prime q is smaller, so q+1 is smaller than this largest prime. Thus the reduced difference is positive.

Both F_U and F_Z are in [1,2), since their vertices are subsets of S. Before reducing their ratio, the positive absolute numerator difference is

\[
T_{U\cup Z}|F_U-F_Z|<T_{U\cup Z}.
\]

Reduction only decreases it, proving (7). Unlike the concurrent chain proof, this argument does not require J subset K or K subset J.

Since lcm(g_J,g_K) divides t, (6)-(7) give

\[
\boxed{g_Jg_K\le tD(J,K)<tT_{J\triangle K}.}\tag{8}
\]

The exact source excess

\[
\alpha=F(S)-1=\frac{\beta^{H(S)}t-1}{Q}
\quad\text{satisfies}\quad0<\alpha<t/\beta^d
\]

when any nonempty block is present. Since |x-y|<=xy-1 for x,y>=1,

\[
D(J,K)\le\alpha T_{J\triangle K},\qquad
\boxed{\beta^d g_Jg_K<t^2T_{J\triangle K}.}\tag{9}
\]

The alpha inequality is non-strict. The second inequality is strict.

## 4. Global mean for arbitrary depth and width

Relabel blocks so b_1<=...<=b_r. Define P_0=1, P_j=b_1...b_j, N=2^r, and L=2^j for 1<=j<=r.

The general gcd-product lemma says that h_1,...,h_m|t implies

\[
\prod_i h_i\mid t\prod_{i<q}\gcd(h_i,h_q).\tag{10}
\]

At each prime-power level with z occurrences, z<=1+binom(z,2); sum these inequalities. This lemma was already proved in both predecessor reports.

Fix all coordinates outside the first j blocks. For that L-point fiber let

\[
\mathcal D_j=\prod_{\{J,K\}\subseteq2^{[j]},\,J\ne K}D(J,K),
\]

over unordered pairs. Fixed outside choices cancel from every ratio, so this integer is the same in every fiber. Equations (6) and (10) give

\[
\boxed{\prod_{J\subseteq[r]}g_J\mid
(t\mathcal D_j)^{N/L}.}\tag{11}
\]

Each coordinate is in exactly L^2/4 pair differences. Applying (7) over all pairs yields

\[
\mathcal D_j<P_j^{L^2/4},\qquad
\boxed{\operatorname{GM}(g_J)
\le t^{1/L}P_j^{L/4}.}\tag{12}
\]

Here GM is the geometric mean over the N cuts. One can retain strictness in the last inequality; the weak form is sufficient.

Because P_j^r<=T^j<=Q^j and t<Q, define

\[
\varepsilon'_r=
\min_{1\le j\le r}\left(2^{-j}+\frac{j2^j}{4r}\right).
\]

Then

\[
\boxed{\operatorname{GM}(g_J)
\le\min\{t,Q^{\varepsilon'_r}\},\qquad
\varepsilon'_r\longrightarrow0.}\tag{13}
\]

For r>=16, epsilon'_r<(5/4)sqrt(log_2(r)/r). Indeed put b=log_2(r)>=4 and choose j=floor((1/2)log_2(r/b))+1. Then 1<=j<=b/2, 2^j<=2sqrt(r/b), and 2^(-j)<sqrt(b/r), which bound the two terms by sqrt(b/r) and one quarter of that value. Unlike the singleton result, epsilon'_r<=1/2 is not valid for all r: epsilon'_1=1 and epsilon'_2=3/4.

Two refinements keep more arithmetic information:

\[
\boxed{\operatorname{GM}(g_J)
\le t^{1/L}\alpha^{(L-1)/2}P_j^{L/4},}\tag{14}
\]

\[
\boxed{\operatorname{GM}(g_J)
\le t^{1/L}\left(\prod_{i=1}^j E_i\right)^{1/2}
P_j^{(L-2)/4}.}\tag{15}
\]

For (14), there are L(L-1)/2 pairs in a fiber, each satisfying the alpha bound. For (15), the L/2 adjacent pairs on coordinate i have difference exactly E_i, and each coordinate occurs in L(L-2)/4 nonadjacent differences. These are inequalities; alpha is rational and is not used as an integer divisor. If every chosen block is a singleton ordinary root, E_i=1 and (15) recovers the predecessor mean estimate.

## 5. Exponential tails at every positive Q-scale threshold

**Subset lemma.** For any s>=2 distinct cuts in a j-coordinate fiber,

\[
\boxed{\prod_{a=1}^s g_{J_a}
\le t\prod_{a<b}D(J_a,J_b)
<tP_j^{\lfloor s^2/4\rfloor}.}\tag{16}
\]

If x_i of the s choices contain coordinate i, the product of their pair weights is product_i b_i^[x_i(s-x_i)], and x_i(s-x_i)<=floor(s^2/4). This proves (16) from (7) and (10).

A general numerical form is useful: for any threshold U>0, if

\[
U^s\ge tP_j^{\lfloor s^2/4\rfloor},\tag{17}
\]

then each such fiber contains at most s-1 values g_J>=U, so the full density is at most min(1,(s-1)2^(-j)). The strict inequality in (16) excludes equality in (17). When 2^j<s this capacity is already true by cardinality.

**Theorem 2.** Fix 0<theta<1 and choose

\[
s=\lceil2/\theta\rceil,\qquad
f=\lfloor s^2/4\rfloor,\qquad
j=\left\lfloor\frac{r(s\theta-1)}f\right\rfloor.
\]

Then

\[
\boxed{\frac{\#\{J:g_J\ge Q^\theta\}}{2^r}
\le\min\{1,(s-1)2^{-j}\}.}\tag{18}
\]

Here s>=3, s theta>=2, and 0<(s theta-1)/f<1, so 0<=j<r. If a fiber contained s high values, (16), t<Q and P_j<=Q^(j/r) would imply

\[
Q^{s\theta}<Q^{1+(j/r)f}\le Q^{s\theta},
\]

a contradiction. The case j=0 is intentionally included and is trivial. For fixed theta the coefficient (s theta-1)/f is positive, giving exponential decay in r. For theta>=1 the high family is empty by g_J<=t<Q. Thus all positive thresholds are covered.

In particular theta=1/4 gives min(1,7*2^(-floor(r/16))), and theta=1/2 gives min(1,3*2^(-floor(r/4))). From (13), the alternative Markov bound min(1,epsilon'_r/theta) also holds. No fixed common prime factor, bounded number of prime factors, or lower bound t>=Q^delta is assumed. Equation (17) retains actual t and small-denominator budgets when a Q-scale bound is uninformative.

The same weighted projection/ball/Plotkin proofs as in the predecessor apply to (8). In particular

\[
\boxed{\#\{J:g_J\ge Q^{5/6}\}\le2,
\qquad\#\{J:g_J\ge Q^{4/5}\}\le4.}\tag{19}
\]

For a quick check, a family of size m>=2 with all g>=U has pair separation T_(J triangle K)>U^2/t. Multiplication gives (U^2/t)^binom(m,2)<T^floor(m^2/4)<=Q^floor(m^2/4). The ratio floor(m^2/4)/binom(m,2) is <=2/3 for m>=3 and <=3/5 for m>=5. With t<Q this excludes m>=3 at U=Q^(5/6), and m>=5 at U=Q^(4/5). No adjacency-independent-set bound is imported.

## 6. A genuine exact-E boundary: block adjacency can have density one

Take the known exact E with (a,e)=(18,4) and

\[
P=\{3,7,11,13,19,37,79,109,157,313\}.
\]

Its binary source is S={3,7,11,13,19,37,109}. Here Q=262145, d=6, k_*=3, t=61. At

\[
A_0=\{3,11,13,109\},\qquad
I=\{7,19,37\},
\]

the remaining roots are 7,37 and the internal edge is 37->19. Exact values are

\[
R=259,\quad V=320,\quad\Delta=61,\quad u=2379=61\cdot39,
\quad g_{A_0}=61.
\]

Choose one block B_1=I. Then F(B_1)=320/259 and E_1=61. The two block choices have g=[61,61], because the second is the full cut. Thus

\[
\operatorname{GM}(g)=61=\sqrt{tE_1}.
\]

Adjacent coprimality, the singleton mean bound sqrt(t), and the half-density shortcut fail for these arbitrary blocks, even with threshold U=61 and U^2>t. The corrected pair inequality 61<=D=61<259 and refinement (15) both hold. This is an actual E control, not a relaxed-source construction; it is outside H2 since e=4.

## 7. What the source audit established, and what remains open

The source-specific history is recorded in [SOURCE_HISTORY.md](SOURCE_HISTORY.md). The audit reread seven relevant original reports at the starting commit, including the charged-prefix, joint-core, low-leaf-order-hull, and periodic-path results. These were not replaced by the weaker local forest relaxation. In this section the transfer parameters are X=k_(star,2)=d_5 and Y=d_2=k_(star,5)-1; equivalently X=v_5(2^a+1)+sum_(D_2)v_5(p+1) and Y=sum_(D_5)v_2(p+1)=floor(log_2(5^X)).

At fixed transfer X, the existing charged-prefix theorem already bounds five-source e. The existing low-leaf-order-hull result further shows that unbounded binary a would require a fixed low leaf with unbounded true ancestor order. Description-cost and restricted nested-family theorems impose further conditions. None gives a uniform bound on that ancestor order or on general incomparable supports. We do not count those old theorems as new results.

The true prefix identity (4) and two-source terminal relations

\[
t_2=5^X-2^Y,\quad t_5=2^{Y+1}-5^X,
\quad t_2+t_5=2^Y,\quad\gcd(t_2,t_5)=1
\]

were checked explicitly on true controls. They do not currently force a useful nonterminal large-g family. In E(6,1), the five source consists of the single vertex 3 and has cancellation values [1,3]; its only nonterminal cut has g=1. This refutes an unqualified local forcing claim, not an asymptotic H2 theorem.

For reduced height L_A=max(Delta_A/g_A,u_A/g_A), the previous inequality

\[
L_A\ge \frac{tV_A}{2\gamma^{k_*}g_A}
\]

has the direction of a lower bound. Cancellation upper bounds do not prove the existence of cheap residual products or protected low-height blocks. At bounded X, t_2 is bounded while binary Q can grow; Q-scale tails then eventually become empty just from g<=t. Consequently (18) does not by itself address that escape. Relative-t estimates and the Q-scale estimates have different strengths; no pointwise dominance over the concurrent chain theorem is claimed.

Finally, arbitrary-depth independent blocks are not arbitrary dependent chains. Each block here is admissible at one common base. In a long nested chain, later increments may contain descendants whose ancestors lie in earlier increments; such later increments are not independently admissible at the original base. Their denominator roots can be reused through descendants. This report proves no global O_delta(1) support count on all such chains, no uniform bound on r, and no absolute bound on a,e,X.

## 8. Verification and references

The main [audit.py](audit.py) exhausts root-prefix choices and their set partitions in each admitted small fixture, rather than testing only complete components or singleton rows. It checks exact block denominators, incomparable pairs, all fiber divisibilities, both refinements, source prefix identities and the tail statements. A separate [independent_check.py](independent_check.py) exhausts all disjoint admissible block families in eight true-source closures using a separate implementation. Its genuine-source cube count agrees with the main checker. The source-chain probe and the small two-source audit are separate files. All bounds in the proof are unbounded mathematical statements; numerical enumeration caps are only finite-test choices.

The finite source fixtures have no nonempty, nontrivial-capacity instance of the all-theta exponential bound at the recorded thresholds. Empty and capacity-trivial cases are explicitly counted. These tests do not substitute for the proof at large r. Known E examples are outside H2; local source closures need not complete to paired E; relaxed prime forests are separately labelled. See [verification.json](verification.json) for counts, dependencies, hashes and execution scope.

The arithmetic and counting inputs are acknowledged in the two predecessor reports and the private-coordinate report; the all-pair extension and changed mean coefficient are the present additions. No worldwide novelty claim is made. Classical context: S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, [primary PDF](https://www.fq.math.ca/Scanned/27-4/graham.pdf), reread this turn. Its squarefree-odd-part theorem does not cover H2's repeated 5 exponent. The coding-theory primary references and the broader external-literature audit remain linked from the preceding weighted-cancellation-codes report. No new external finiteness theorem is assumed in (5)-(19).
