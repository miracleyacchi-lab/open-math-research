# Zero-charge quotient rigidity and local charge budgets

2026-12-07 JST. Mathematical proof with exact finite regression checks. The original H2 and Erdős 1052 remain open.

## 0. What is proved, and what is inherited

For every baseline m >= 1, consider the odd quotient

$$Q_{m,t}=\frac{2^{mt}+1}{2^m+1},\qquad t>1\text{ odd}.$$

The main theorem assumes only that this quotient has an ordinary-admissible complete forest and zero total five-charge. It assumes neither an actual unitary perfect number nor admissibility of the denominator source, and places no bound on t, height, branching, roots, leaves, or prime labels.

At m = 1 the possibilities are exactly t = 3,5,7; at m = 2 the only possibility is t = 3. For m >= 3, a possible quotient necessarily has

$$m=2^kq^j,\quad k\ge2,\quad j\ge1,\quad q\ge5\text{ prime},\quad t=q.$$

Additional necessary conditions appear in Section 7. These are not sufficient conditions: no quotient in this last exceptional shape is asserted to exist. In particular, the theorem gives at most one individually admissible zero-charge quotient per fixed m >= 2, and mt <= m^2/4 in the exceptional shape. This strengthens the previous zero-budget packing conclusion, which bounded only pairwise forest-disjoint families.

For arbitrary nonnegative five-charge W, the same theorem gives

$$\Omega(t)\le2W(Q_{m,t})+1,$$

with the sharper bounds in Section 8. These hold inside one admissible quotient. They do not bound the size of a prime factor of t.

The proof integrates earlier results rather than claiming all its mechanisms are new. The pure-forest gap, one-path classification, signed-factor obstruction, positive-radical packet argument, and alternating-layer argument were already available. The added work is the complete-forest boundary at m = 1, the m = 4 boundary, removal of actual-E hypotheses from the quotient argument, and the resulting all-baseline local statements. The m = 2 classification is already a corollary of Graham's 1989 theorem; an independent elementary reproof is included in INDEPENDENT_REVIEW.md.

Starting repository commit: cfb13a6736fcb84e78910593e96aa79109a06ba4. Starting ledger blob: 3b4d37c0e312561d0ac3c9b1b2e880a40f0fc930. Exact saved H2 source blob: b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Its exact declaration is copied in TARGET_H2.txt. In particular, H2 includes even e; it assumes e >= 41 and only imposes e = 1 mod 6 when e is odd.

## 1. Definitions, cancellation, and factor additivity

An ordinary prime is a prime other than 2 and 5. For a positive odd integer T, let C(T) be its intrinsic ordinary closure: start with ordinary prime factors of T and repeatedly include ordinary prime factors of p+1 for every included p. The closure is finite, since an ordinary child of p is strictly smaller than p.

Call T ordinary-admissible if every ordinary prime q in the closure satisfies

$$v_q(T)+\sum_{p\in C(T)}v_q(p+1)=1.$$

Thus the ordinary prime factors in the source and in each row occur with exponent one, each vertex has exactly one supplier, and the closure is a complete forest. Arbitrary powers of 5 are still allowed in the source and rows. Define

$$H(T)=\sum_{p\in C(T)}v_2(p+1),\qquad
W(T)=v_5(T)+\sum_{p\in C(T)}v_5(p+1),$$

$$F(T)=\prod_{p\in C(T)}(1+1/p).$$

Empty forests are allowed. Exact cancellation yields

$$TF(T)=2^{H(T)}5^{W(T)}. \tag{1}$$

Pure, or zero-charge, means W(T)=0, including the direct source valuation. Merely requiring pure rows is not enough.

If an admissible T is factored as a product of odd integers T_i, each factor is admissible and their complete ordinary forests are pairwise disjoint. Indeed a repeated ordinary source factor already violates admissibility; otherwise take a largest common ordinary descendant. It receives different source or parent supplies, a contradiction. Powers of 5 may occur in several factors, but their valuations add. Consequently

$$W(T)=\sum_i W(T_i),\qquad H(T)=\sum_iH(T_i),\qquad
F(T)=\prod_iF(T_i). \tag{2}$$

This is the inherited complete-closure factor lemma, not an assumption that disjoint root sets alone suffice.

## 2. Prior pure-forest estimates, with their scopes

The following results concern arbitrary finite complete pure ordinary forests, without E.

### 2.1 Uniform pure bound

Recovered/pure_prefix_cap, M1, proves

$$F\le C_*=
\frac{1180591620717411303424}{600933325557896522919}
<1.964597<2. \tag{3}$$

Here is the finite-bound mechanism, to make the dependency concrete. Select the smallest child at each nonleaf. The selected links partition the forest into paths starting at distinct Mersenne leaves. For any upward path starting at p, successive labels obey q >= 2p-1, so its abundance is at most U(p)=(p+1)/(p-1). At a branching step in this particular partition, q >= L(p)=2p(p+2)-1. A unary pure step has q=2^h p-1.

Set E(p)=U(p) for p >= 10000. Below that threshold, bound the remaining path by

$$E(p)=\frac{p+1}{p}\max\{1,U(L(p)),E(q),U(q_0)\},$$

where E(q) ranges over all ordinary prime unary candidates q<L(p), q<10000, and q_0, when present, is the least unary candidate at least 10000 but below L(p). The last candidate need not be prime. The recursion terminates because q>p. This is an envelope for unbounded paths, not a restriction on their labels.

The exact values are

| leaf | E(leaf) |
|---:|---:|
| 3 | 1440/967 |
| 7 | 8192/6583 |
| 31 | 8192/7791 |
| 127 | 8192/8127 |
| 8191 | 4096/4095 |

All other possible leaf exponents are odd and at least 17. Their path-factor product is at most 49152/49151, because the sum of 2^(1-h) over all odd h >= 17 is 1/49152 and a finite product of (1-z_i) is at least 1-sum z_i. Multiplying gives (3). This continuation independently recomputes these five envelope values by exact trial primality and rational arithmetic; it does not rerun the old larger sparse-prefix search.

### 2.2 Three-free bound

The earlier prime-power-budget report, Section 2, proves

$$3\notin C,\quad W=0\quad\Longrightarrow\quad
F\le U_*=\frac{767725404160}{576249850323}<\frac43. \tag{4}$$

Its individual leaf-path caps are 45760/36771 at leaf 7, 256/243 at leaf 31, and 64/63 at leaf 127; the remaining odd exponents at least 13 contribute at most 3072/3071. These caps allow branching. The proof uses that all labels are 1 mod 3, hence all own dyadic charges are odd, and treats the first few forced prime steps separately. The full proof was reread. This old result is not replaced by a newly proposed weaker F<2 estimate.

Primary internal sources, immutable at the starting commit:

- [Pure-prefix M1](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/2026-12-02/Recovered/pure_prefix_cap/README.md), blob aa84276ba5dacbca801cf18a24fae43f4bd25230.
- [Prime-power budget](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Research/2026-12-02/prime-power-budget/README.md), blob 9f6110a09862b31975533745b576d314a53f7820.

## 3. Exact normalization of a pure quotient

Let Q=Q_(m,t), d=m(t-1). Directly

$$2^{d-1}<Q<2^d.$$

If Q is admissible and pure, (1), F>=1, and (3) force the integer H to equal d. Therefore

$$\boxed{H(Q)=m(t-1),\qquad
F(Q)=\frac{1+2^{-m}}{1+2^{-mt}}.} \tag{5}$$

No abundance hypothesis has been silently added. The inequality F<2 follows from the pure-forest theorem.

Every pure leaf has the form 2^h-1, with h prime. Its own factor and (5) imply h>m. More generally every vertex p satisfies p>2^m.

If m>=3 is odd, all leaf exponents are odd and at least m+2. The path bound of Section 2 gives, writing x=2^(-m),

$$F(Q)\le\frac1{1-2x/3}.$$

But (1+x)(1-2x/3)>1+x^3 for x<=1/8; subtracting gives x(1-2x-3x^2)/3>0. Since t>=3, this contradicts (5). Thus no pure quotient exists for odd m>=3.

If m is even, the leaf

$$\ell=2^{m+1}-1 \tag{6}$$

is compulsory. Otherwise all leaf exponents are odd and at least m+3, whence F<=1/(1-x/3), whereas (1+x)(1-x/3)>1+x^3. In particular m+1 must be prime.

For even m>=6, the first parent of this leaf must be

$$r=2^{m+2}-3. \tag{7}$$

To see this, (5) excludes 3, so all ordinary labels are 1 mod 3 and all row dyadic charges are odd. If the path stops at ell, or its first effective multiplier is not 2, that multiplier is at least 8: a larger unary exponent is at least 3, and a branch has another child at least 7. The ell-path contributes at most 1/(1-5x/8), and the other leaf-paths contribute at most 1/(1-x/3). Their product is strictly less than 1/(1-x+2x^2), since

$$ (1-5x/8)(1-x/3)-(1-x+2x^2)
=x(1-43x)/24>0.$$

On the other hand (5) is at least (1+x)/(1+x^3)=1/(1-x+x^2), a contradiction. This argument is inherited from the earlier packet proof, now justified for the local quotient by (3).

## 4. Boundary baselines and the signed obstruction

### 4.1 Baseline m=1: complete forests

The separate proof in BASELINE_ONE.md supplies the missing branch-independent boundary. It uses (4) and (5) to force leaf 3 and exclude leaf 7. Follow the entire ancestor path of 3. Deleting it leaves a complete three-free forest. The four possibilities for the initial path give the following upper bounds:

| initial path condition | upper bound for the whole forest |
|---|---:|
| first parent neither 11 nor 23, or absent | 536870912/360440199 |
| first parent 23 | 4294967296/2867850279 |
| first parent 11, next parent not 43 or absent | 8388608/5610717 |
| initial path 3,11,43 | 4194304/2816107 |

In the last two cases the abundance bound F<3/2 additionally excludes leaves 31 and then 127. All side trees and arbitrarily long tails are included in these estimates.

The maximum is 4294967296/2867850279, strictly less than 1024/683, the value of (5) at t=11. Monotonicity excludes every odd t>=11. At t=9, Q=171=3^2*19 is not admissible. The remaining values t=3,5,7 have exactly the forests {3}, {3,11}, {3,11,43}. This proves the all-forest classification, rather than assuming a single path.

### 4.2 Baseline m=2: a classical consequence, with a second proof

The only pure quotient is Q_(2,3)=13, with forest 13 -> 7.

For a short proof from a primary classical theorem, (5) gives F(Q)<5/4, hence 3 is absent from its closure. Adjoin the separate leaf 3 and define

$$N=2^{2t}\,5\,3\prod_{p\in C(Q)}p.$$

All odd prime factors are distinct. The cancellation QF=2^(2t-2), together with 5+1=6 and 3+1=4, gives sigma*(N)=2N. S. W. Graham's theorem classifies unitary perfect numbers with squarefree odd part as 6, 60, and 87360. Since 2t>=6, N=87360 and t=3.

See [Graham, Fibonacci Quarterly 27 (1989), 317-322](https://www.fq.math.ca/Scanned/27-4/graham.pdf), theorem on page 317. This is a prior theorem, not a new classification claim. INDEPENDENT_REVIEW.md also gives a self-contained signed-factor, one-leaf, and modular-compositeness proof of the same local corollary.

### 4.3 Baselines m=2 mod 4, m>=6

This is the signed-quotient argument already used in divisibility-transfer M1, with its actual-E hypotheses removed by (5).

Write m=2s with s>=3 odd, z=st, and

$$A_s^\epsilon=2^s+\epsilon2^{(s+1)/2}+1,\quad \epsilon\in\{+1,-1\}.$$

The two factors are coprime. For t=1,3,5,7 mod 8, the divisibility A_s^epsilon | A_z^eta holds with eta=epsilon,-epsilon,-epsilon,epsilon, respectively. This follows by setting U=2^s, V=2^((s+1)/2) modulo A_s^epsilon: U^2=-1, U+1=-epsilon V.

The resulting integer quotients Q_epsilon are factors of Q_(m,t), with disjoint pure forests. Let

$$x=2^{-(s-1)/2},\quad y=2^{-(z-1)/2},\quad
f_\epsilon(v)=1+\epsilon v+v^2/2.$$

Then 0<y<x<=1/2, y<=x^3, and

$$R_\epsilon=\frac{Q_\epsilon}{2^{z-s}}
=\frac{f_\eta(y)}{f_\epsilon(x)}.$$

For denominator sign minus, R_->1: if eta is minus this is monotonicity of f_-, and if eta is plus it is immediate. For denominator sign plus, R_+>1/2 because its numerator is at least 7/8 and denominator at most 13/8. The quantities R_epsilon F(Q_epsilon) are powers of two, hence are at least 2 and 1 respectively. Their product is exactly 1, because the sum of the two heights is m(t-1)=2(z-s) by (5). Contradiction.

## 5. The power-of-two boundary m=4

For m=4, every leaf exponent exceeds 4. Leaves 3 and 7 are absent. The individual envelope factors from Section 2 give

$$F(Q)\le
\frac{8192}{7791}\frac{8192}{8127}\frac{4096}{4095}
\frac{49152}{49151}
=\frac{4503599627370496}{4248038789094555}
<\frac{256}{241}.$$

The last quantity is (5) at t=3 and is its minimum for odd t>=3. Thus every nontrivial pure quotient at m=4 is excluded. This fills the k=2 boundary omitted from the earlier H2-specific high-dyadic argument.

For every other power-of-two baseline b=2^k, k>=3, (6)-(7) exclude pure quotients:

- If k is odd, b=2 mod 3, so b+1 is composite.
- If k is even and b=4 mod 5, b+1 is a proper multiple of 5.
- If k is even and b=1 mod 5, then b=6 mod 10, so 11 divides 2^(b+2)-3, and this parent is greater than 11.

Thus no baseline m=2^k with k>=2 permits a nontrivial pure quotient.

## 6. Cyclotomic packets inside a single quotient

Now let 4|m and write m=b u with b=2^k, k>=2, u odd. Put v=ut. The integer quotient factors exactly as

$$Q_{m,t}=\prod_{\substack{d\mid v\\d\nmid u}}Q_d,\qquad
Q_d=\Phi_{2bd}(2). \tag{8}$$

In an admissible quotient these packet forests are complete and disjoint by (2). No statement that packets are primitive prime factors is needed.

For a general odd d, put R=rad(d), c=d/R, z=bc, x=2^(-z), D=b phi(d), and epsilon=mu(R). The elementary cyclotomic normalization is

$$\frac{Q_d}{2^D}
=(1+x)^\epsilon
\prod_{\substack{j\mid R\\j>1}}(1+x^j)^{\mu(R/j)}. \tag{9}$$

The sum of the remaining increments is at most S=x^3/(1-x^2). The prior packet-envelope proof gives:

$$\epsilon=+1:\quad 1<Q_d/2^D\le1+x; \tag{10}$$

$$\epsilon=-1,\ x\le1/256:\quad
1-x<Q_d/2^D<1-x+2x^2<1. \tag{11}$$

In (10) equality on the right occurs only at d=1. For completeness, separate the factor with the least prime index from the remaining indices to obtain the upper bound 1+x; the other factors have total increment at most x^3/(1-x^2). For (11), use the finite product bounds 1-S and 1/(1-S), and S<x^2, 2S<x^2. These estimates and their sign analysis are inherited from prime-power-budget Section 3 and divisibility-transfer.

Suppose the whole quotient is pure. If a new packet has epsilon=+1, its pure cancellation and (10) force

$$F(Q_d)\ge\frac2{1+x}\ge\frac{32}{17}.$$

But F(Q_d)<=F(Q_(m,t))<1+2^(-m)<=17/16. Contradiction. Therefore every new divisor in (8) has an odd number of distinct prime factors.

If a prime q has increased multiplicity between u and v, and some different prime r divides v, then

$$d=q^{v_q(u)+1}r$$

is a new divisor with two distinct prime factors. This is impossible. Hence u and v are both powers of the same prime, allowing u=1.

If u=1, the new packet d=q is Q_(b,q). It is a pure quotient at a power-of-two baseline, already excluded in Section 5. We obtain

$$u=q^j,\quad j\ge1,\qquad t=q^\ell,\quad \ell\ge1. \tag{12}$$

## 7. At most one prime layer can remain

Each new packet in (12) is the pure quotient

$$Q_{bq^{j+i},q},\qquad 0\le i<\ell.$$

If q=3, let M=b3^(j+i)>=12. Its exact height is 2M, whereas every leaf exponent exceeds M. There can be only one leaf, so the entire forest is one pure path. The prior pure-path classification permits only (M,t)=(1,3),(1,5),(1,7),(2,3), a contradiction. This use of the path theorem is justified by the leaf count; branching has not been discarded without proof.

Thus q>=5. For every new layer the compulsory leaf and parent of Section 3 apply. They exclude a baseline M>=6 whenever M=2 mod 3, M=4 mod 5, or M=6 mod 10.

Among any two consecutive indices j+i:

- If k is odd, an even index gives M=2 mod 3, because q!=3.
- If k is even and q!=5, an even index gives M=+1 or -1 mod 5. The minus case is M=4 mod 5; the plus case, since M is even, is M=6 mod 10.
- If k is even and q=5, an odd index gives M=2 mod 3.

Hence two consecutive new layers cannot both be pure, so ell=1. This proves the main necessary shape

$$\boxed{m=2^kq^j,\ k\ge2,\ j\ge1,\ q\ge5\text{ prime},\ t=q.} \tag{13}$$

Useful further necessary congruences are:

| case | necessary conditions |
|---|---|
| k odd | j odd and q=2 mod 3 |
| k even, q!=5 | j odd, q=1 mod 3, and q=2 or 3 mod 5 |
| k even, q=5 | j even |

In every case both 2^(m+1)-1 and 2^(m+2)-3 must be prime. The table and primality conditions are necessary only.

Combining Sections 3-7, every nontrivial pure-admissible quotient has a prime multiplier. At m>=2 there is at most one possible multiplier; for the exceptional shape it is the unique odd prime dividing m, and

$$mt=mq\le m^2/4.$$

At m=1 the three actual quotient forests all contain leaf 3. Thus, for every fixed m, a family of nontrivial pure quotients with pairwise disjoint complete forests has size at most one. This last assertion includes m=1, although that baseline has three individually admissible quotients.

## 8. Arbitrary local charge: multiplicity budgets inside one candidate

Now assume only that Q_(m,t) is ordinary-admissible; W may be positive. Choose any ordering of the prime factors of t, counted with multiplicity, and write

$$1=s_0\mid s_1\mid\cdots\mid s_r=t,\qquad
s_{i+1}/s_i=q_i\text{ prime},\quad r=\Omega(t).$$

The successive quotients Q_(m s_i,q_i) multiply to Q_(m,t), and (2) gives exact charge additivity. Two consecutive increments cannot both have charge zero, since their product would be a pure admissible quotient with composite multiplier q_i q_(i+1), contrary to Section 7.

If p increments have positive charge and z have zero charge, then p<=W and z<=p+1. Consequently

$$\boxed{\Omega(t)\le2W(Q_{m,t})+1.} \tag{14}$$

Ordering the prime factors gives the following refinements.

| assumptions | bound |
|---|---|
| m=1 or m=2 | Omega(t) <= W+1 |
| m>=3 odd, or m=2 mod 4 with m>=6 | Omega(t) <= W |
| 4 divides m and the odd part of mt has at least two distinct prime factors | Omega(t) <= W |
| m is a power of two at least 4 | Omega(t) <= 2W |

For the first row, only the first increment can be pure; every later baseline is at least 3 and odd, or at least 6 and 2 mod 4. The second row has no pure increment at all. For the third row:

1. If the odd part of m already has at least two prime factors, no increment can have the shape (13).
2. If it is q^j and t contains another prime r, put r first; that step is positive and all later baselines have two prime factors.
3. If m is a power of two and t contains two primes q,r, put q,r first; both steps are positive, and so are all later steps.

For the final row the first increment is positive by Section 5, and zeros cannot be adjacent, so z<=p. These arguments include empty forests of positive-charge factors such as powers of 5.

### 8.1 Consequences for a complete binary source

Let 2^a+1 itself be ordinary-admissible, write a=b u with b=2^k and u odd, and put

$$X=W(2^a+1),\qquad X_b=W(2^b+1).$$

Factor additivity gives W(Q_(b,u))=X-X_b. When u=1 this is the empty quotient 1, with charge and Omega(u) both zero; the stated conclusions are immediate. The following assertions concern intrinsic binary sources and so apply to every actual E balance, for both parities of e.

If b=2, then X_b=1. The first row of the table gives

$$\boxed{\Omega(u)\le X.} \tag{15}$$

If u has any prime divisor other than 3, put that prime first. The m=2 boundary theorem makes the first increment positive, and all later increments are positive. Thus

$$\Omega(u)\le X-1\quad
\text{if }u\text{ has a prime divisor other than }3. \tag{16}$$

If b>=4, admissibility of the baseline implies X_b>=1. For b=4 the source 17 is actually inadmissible because 17+1 contains 3^2. For b>=8, a pure source would have F>=2^(b+1)/(2^b+1)>=512/257>C_*, contradicting (3). Hence

$$\boxed{\Omega(u)\le2(X-X_b)\le2X-2.} \tag{17}$$

If u has at least two distinct prime factors, the stronger third row gives

$$\boxed{\Omega(u)\le X-X_b\le X-1.} \tag{18}$$

For odd a the earlier stronger divisor-count theorem tau(a)-1<=X remains available and is not counted as new. For the odd-e H2 subcase, signed-charge-cores already gives the stronger Omega(u)<=X-4 using additional H2 inputs. Thus (15)-(16) are not a numerical improvement of that subcase; their point is validity without e-parity assumptions, and even for an admissible binary source without a full E completion. Likewise the prior asymptotic divisor bounds at fixed transfer remain relevant; the explicit linear bounds here do not supersede stronger asymptotic statements.

### 8.2 The inherited packet potential also localizes

There is a further general-charge consequence. Let b=2^k>=8, let u be odd and positive, and let t>1 be odd; assume only that Q_(bu,t) is ordinary-admissible. Define

$$\mathcal C(u)=
\frac{\prod_{q^j\parallel u}(1+j)+\prod_{q^j\parallel u}(1-j)}2
+\begin{cases}2^{\omega(u)-1},&u>1,\\0,&u=1.\end{cases}$$

The first term counts divisors with an even number of distinct prime factors, including 1; the second counts squarefree divisors with an odd number.

Every such packet has positive charge even without an actual E or an abundance bound on the whole quotient. For an even-radical pure packet, (10) would give F>=512/257>C_*, impossible. For a squarefree odd-radical pure packet, put R=Q_d/2^D. Equations (11) and (3) put the dyadic power RF in (1/2,2), so RF=1 and F=2^D/Q_d. The leaf and first-parent proof of Section 3 applies with x=2^(-b): missing the smallest leaf gives F<=1/(1-x/3), and a missing first parent gives F<=1/((1-5x/8)(1-x/3)), both contradicting (11). The power-of-two congruences in Section 5 then exclude it.

The selected divisor sets are nested for u|v=ut, so

$$\boxed{W(Q_{bu,t})\ge\mathcal C(ut)-\mathcal C(u)\qquad(b\ge8).} \tag{19}$$

This is the same potential and counting mechanism as prior divisibility-transfer M4. Its contribution here is validity for an individual ordinary-admissible quotient, with no actual-E or e-parity/filter hypothesis.

## 9. Relation to the open target

For an actual n=2^a 5^e product(p), with distinct ordinary primes p, the unitary-perfect equation is

$$(2^a+1)(5^e+1)\prod_p(p+1)
=2^{a+1}5^e\prod_p p.$$

It implies ordinary-admissibility of both complete source forests. Thus the new local statements are necessary conditions on actual H2 candidates. They remove the need to compare two hypothetical full solutions when using a quotient internally.

They do not produce an absolute upper bound on a. In particular:

- A large prime multiplier can have Omega(t)=1.
- Positive local charge can increase; none of (14)-(19) bounds it above.
- The exceptional shape (13) has not been proved empty.
- Unbounded source exponents in divisibility antichains are not controlled by a bound on a zero-charge successor of a fixed baseline.
- These proofs do not resolve the earlier low-leaf/high-ancestor escape in general.

The earlier single-row half bound and ancestor-prefix bound were found in stronger form in joint-budgets and are not claimed as results of this continuation. Pure F<2 was also inherited. HISTORY_AUDIT.md identifies the exact prior documents and distinguishes mathematical reuse from the present scope extension.

## 10. Verification and literature

The companion programs use exact integers and rational arithmetic. They check the small leaf-envelope recursion, all displayed rational gaps, actual complete quotient forests, source-versus-quotient distinction, factor additivity, prime-factor orderings, packet counts, and known E controls outside H2. Finite regression bounds are test bounds only; the unbounded quantifiers are carried by the proofs above. Detailed counts and hashes are in verification.json and the individual JSON outputs.

The independent reviewers read the boundary proofs and all local-budget and source corollaries. No Lean or Lake executable is available locally, so no new Lean kernel acceptance, official checker acceptance, or axiom audit is claimed.

Relevant primary sources and exact closest internal predecessors:

- S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part, Fibonacci Quarterly 27 (1989), 317-322, [PDF](https://www.fq.math.ca/Scanned/27-4/graham.pdf). The original theorem was reread in this continuation.
- M. V. Subbarao and L. J. Warren, Unitary Perfect Numbers, Canadian Mathematical Bulletin 9 (1966), 147-153, [DOI](https://doi.org/10.4153/CMB-1966-018-4). Historical foundational source, already covered by the earlier literature audit.
- [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean), checked again: the finiteness problem remains categorized as research open.
- [Divisibility-transfer](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/divisibility-transfer-20261205/PROOF.md), blob 086c50b83580abb15868becfe28c2796e5f5ca38: signed obstruction, high-dyadic packet mechanism, actual-E equal-transfer successors, and the packet potential.
- [Uniform binary quotient](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/uniform-binary-quotient-20261206/PROOF.md), blob 94b7a45d227d479b43f410e76abc18cd7b397041: the four-case pure-path classification and general path-cofactor bound.
- [Previous quotient packing](https://github.com/miracleyacchi-lab/open-math-research/blob/301b905fb1d734b92bb688e62119d394ad03a258/Erdos1052/Reports/odd-quotient-packing-20261207/PROOF.md), blob fd14c4d90167ac57ab58b17956982312c5712f01: bounded-charge leaf palette and pairwise-disjoint packing. Its positive-budget results remain in force.

The prior audit of Hargrave v2, de Boer, the other classical bounds, and the unsupported bridge in Maciejewski is retained in the research ledger. It is not described as a fresh complete literature rereading here. No worldwide priority or exhaustive-all-literature claim is made. No official submission, external message, role change, or lease change accompanies this report.
